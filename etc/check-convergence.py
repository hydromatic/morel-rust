#!/usr/bin/env python3
# Licensed to Julian Hyde under one or more contributor license
# agreements.  See the NOTICE file distributed with this work
# for additional information regarding copyright ownership.
# Julian Hyde licenses this file to you under the Apache
# License, Version 2.0 (the "License"); you may not use this
# file except in compliance with the License.  You may obtain a
# copy of the License at
#
# http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing,
# software distributed under the License is distributed on an
# "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,
# either express or implied.  See the License for the specific
# language governing permissions and limitations under the
# License.
"""Gate that a propagation commit converges morel-rust's `.smli` test files
toward morel-java's, instead of leaving sections behind.

The purpose of a propagation is to move `.smli` changes from morel-java to
morel-rust. This script measures whether that actually happened, by comparing
*deltas*:

    rust commit  vs  rust parent          (what rust changed)
    java commit  vs  java parent          (what java changed)

For every shared `.smli` file it computes the number of differing lines
between rust and java BEFORE the commit (at the parents) and AFTER (at the
commits). The gate fails if any file becomes MORE divergent — that is a
section that java changed but rust did not follow, even if other files
converged enough to hide it in the net.

Usage:
    etc/check-convergence.py [RUST_COMMIT] [--java JAVA_SHA]
                             [--java-repo PATH] [--verbose]

If JAVA_SHA is omitted it is read from RUST_COMMIT's message, from its
`Propagates hydromatic/morel commit <sha>` lines; with several, the
comparison runs from the parent of the earliest to the latest.
"""
import argparse
import difflib
import os
import re
import subprocess
import sys

RUST_PREFIX = "tests/script/"
JAVA_PREFIX = "src/test/resources/script/"
# There is deliberately no default morel-java checkout. A hardcoded
# path is not a criterion, it is a guess about which clone is current,
# and the two ports guessed differently -- morel-rust at ~/dev/morel.0,
# morel-go at ~/dev/morel.1 -- so the same propagation could pass one
# gate and fail the other. Pass --java-repo; any clone containing the
# commit being measured against gives the same answer, because the
# commits, not the path, are what the comparison is pinned to.


def git(repo, *args):
    """Runs git in `repo`, returning stdout (empty string on failure)."""
    r = subprocess.run(
        ["git", "-C", repo, *args],
        capture_output=True,
        text=True,
    )
    return r.stdout if r.returncode == 0 else None


# The script corpus, by extension. A `.smli` script carries its own
# expected output and reproduces itself; a `.sml` script's transcript
# is the companion `.sml.out`, and both halves count, since a
# divergence may live in either. `.smli` does not end in `.sml`, so
# the suffixes do not overlap.
SCRIPT_SUFFIXES = (".smli", ".sml", ".sml.out")


# Divergences from morel-java that morel-rust has decided to keep, and
# why. A file named here may differ by at most the lines given; the
# gate reports it every run rather than failing, and anything beyond
# the bound is still a regression.
#
# This is for a difference that has been settled, not one that is
# merely outstanding. A file morel-rust has not caught up with yet
# belongs in the divergence report, where it reads as work to do.
ACCEPTED = {
    "relational.smli": (
        435,
        "`Sys.plan` and `Sys.planEx` print morel-rust's own formats "
        "(slot numbers; the step list where morel-java prints the "
        "tree), and statements that only morel-rust has.",
    ),
    "simple.smli": (
        260,
        "statements that only morel-rust has: some on which morel-java "
        "is wrong (`val SOME x :: y = option_list` fails to type-check; "
        "a lexical error stops the script), and copies of comment tests "
        "that the file has elsewhere.",
    ),
    "optimize.smli": (
        184,
        "tests of `inlinePassCount` added here and not yet in "
        "morel-java, to be propagated there; `Sys.planEx` still "
        "prints the step list where morel-java prints the tree; "
        "`Sys.plan` writes morel-rust's own format (`pat bind(0)`, "
        "`get(0)`); a condition that refers to the row from inside a "
        "query is not wrapped in `let val v$0 = r`; and a query that "
        "reads its ordinal projects its row to a record first; and a "
        "semi-join's right element has one name, where morel-java "
        "names it after the query in the join's header and `e` in its "
        "condition.",
    ),
    "hybrid.smli": (
        394,
        "morel-rust has no Calcite, so `Sys.plan` shows a filter "
        "evaluated locally over the dataset inlined as a constant where "
        "morel-java shows a pushed-down plan, it omits the tests of "
        "what a `decimal` literal or aggregate pushes down, and "
        "`Sys.planEx` still prints the step list where morel-java "
        "prints the tree.",
    ),
    "built-in/sys.smli": (
        58,
        "`Sys.planEx` still prints the step list where morel-java "
        "prints the tree.",
    ),
    "such-that.smli": (
        318,
        "`Sys.planEx` differs from morel-java's in the plans "
        "themselves: a condition that refers to the row is not "
        "wrapped in `let val v$0 = r`, `elem` of a collection becomes "
        "`group` and `sort` where morel-java filters an extent, and "
        "some intermediate collections are lists where morel-java's "
        "are bags.",
    ),
}

# Scripts that morel-rust does not have yet because they test the Spark
# adapter, whose propagation is held back until morel-java's Spark work
# settles. While morel-rust lacks such a file, the gate skips it, rather
# than counting every morel-java change to it as divergence; once
# morel-rust has the file, it is measured like any other.
DEFERRED = {
    "built-in/spark.smli",
    "spark.smli",
    "spark-disabled.smli",
    "spark-divergence.smli",
    "spark-error.smli",
    "spark-exec.smli",
    "spark-live.smli",
    "spark-plan.smli",
    "spark-plan-generated.smli",
    "triple.smli",
}


def script_files(repo, commit, prefix):
    """Relative script paths (below `prefix`) present at `commit`."""
    out = git(repo, "ls-tree", "-r", "--name-only", commit)
    if out is None:
        sys.exit(f"error: cannot list files at {commit} in {repo}")
    files = set()
    for line in out.splitlines():
        if line.startswith(prefix) and line.endswith(SCRIPT_SUFFIXES):
            files.add(line[len(prefix):])
    return files


def file_at(repo, commit, prefix, rel):
    """Content of `prefix+rel` at `commit`, or empty if absent."""
    out = git(repo, "show", f"{commit}:{prefix}{rel}")
    return out if out is not None else ""


# A section that morel-rust keeps and morel-java does not have, such as
# a test on which morel-java is wrong, is marked
#
#   (*) begin port-only: <reason>
#   ...
#   (*) end port-only
#
# and is removed from morel-rust's file before it is compared, so that it
# neither counts as divergence nor hides any. To Morel both lines are
# ordinary comments.
PORT_ONLY_BEGIN = "(*) begin port-only:"
PORT_ONLY_END = "(*) end port-only"


def strip_port_only(content, where):
    """Removes the port-only blocks from a script's content. Exits with
    an error if a block has no reason, is nested in another, or is not
    closed; `where` names the file in the message."""
    out = []
    begin = None
    for n, line in enumerate(content.splitlines(keepends=True), 1):
        stripped = line.strip()
        if stripped.startswith(PORT_ONLY_BEGIN):
            if begin is not None:
                sys.exit(f"error: {where}:{n}: port-only block inside the "
                         f"one that begins at line {begin}")
            if not stripped[len(PORT_ONLY_BEGIN):].strip():
                sys.exit(f"error: {where}:{n}: port-only block without a "
                         f"reason")
            begin = n
        elif stripped == PORT_ONLY_END:
            if begin is None:
                sys.exit(f"error: {where}:{n}: end of a port-only block "
                         f"that did not begin")
            begin = None
        elif begin is None:
            out.append(line)
    if begin is not None:
        sys.exit(f"error: {where}:{begin}: port-only block without an end")
    return "".join(out)


# The expected output of a statement that calls `Sys.plan` or
# `Sys.planEx` is each implementation's own description of how it
# evaluates the statement before it, so it is removed from both sides
# before they are compared: plan text is never divergence. The
# statement itself still counts.
PLAN_CALL = re.compile(r"\bSys\.plan(Ex)?\b")
# A line comment, `(*)` to the end of the line, then a block comment.
COMMENT = re.compile(r"\(\*\)[^\n]*|\(\*.*?\*\)", re.DOTALL)


def strip_plans(content):
    """Removes the expected output of each `Sys.plan` or `Sys.planEx`
    statement from a script's content."""
    out = []
    statement = []
    dropping = False
    for line in content.splitlines(keepends=True):
        if line.startswith(">"):
            if not dropping and statement:
                dropping = bool(
                    PLAN_CALL.search(COMMENT.sub("", "".join(statement))))
                statement = []
            if dropping:
                continue
        else:
            dropping = False
            statement.append(line)
        out.append(line)
    return "".join(out)


def diff_lines(a, b):
    """Number of differing lines between two file contents (added + removed,
    ignoring the unified-diff header lines)."""
    a_lines = strip_plans(a).splitlines(keepends=True)
    b_lines = strip_plans(b).splitlines(keepends=True)
    n = 0
    for line in difflib.unified_diff(a_lines, b_lines, n=0):
        if line.startswith(("+++", "---", "@@")):
            continue
        if line.startswith(("+", "-")):
            n += 1
    return n


def java_shas_from_message(repo, commit):
    """Extracts the morel-java SHAs from `commit`'s 'Propagates ...
    commit' lines. A commit may propagate several morel-java commits,
    one line each, when it brings in the tests of some whose code
    changes it did not need."""
    msg = git(repo, "log", "-1", "--format=%B", commit) or ""
    return re.findall(r"[Pp]ropagates\s+\S*\s*commit\s+([0-9a-f]{7,40})",
                      msg)


def java_range(java_repo, shas):
    """The earliest and latest of morel-java commits `shas`, which must
    lie on one line of history. Exits with an error if one is unknown,
    or if two are on different branches."""
    full = []
    for sha in shas:
        out = git(java_repo, "rev-parse", sha)
        if out is None:
            sys.exit(f"error: bad java commit {sha} in {java_repo}")
        full.append(out.strip())

    def before(a, b):
        return subprocess.run(
            ["git", "-C", java_repo, "merge-base", "--is-ancestor", a, b],
            capture_output=True).returncode == 0

    earliest = latest = full[0]
    for sha in full[1:]:
        if before(sha, earliest):
            earliest = sha
        elif before(latest, sha):
            latest = sha
        elif not (before(earliest, sha) and before(sha, latest)):
            sys.exit(f"error: java commits {earliest[:9]} and {sha[:9]} "
                     f"are not on one line of history")
    return earliest, latest


def java_sha_for(repo, commit):
    """The morel-java commit to measure `commit` against, and whether it
    came from an ancestor.

    A propagation names its morel-java commits, and is measured against
    the latest of them and the parent of the earliest: morel-java changed
    something, and the question is whether this commit followed.

    A commit of the port's own -- a refactor, a bug fix, anything with no
    `Propagates` line -- is measured against a single morel-java commit,
    the one the nearest ancestor propagated. morel-java does not move, so
    any script that grows more divergent grew that way here. That is how
    morel-rust lost #464: `abc7976` reverted `built-in/sys.smli` to a raw
    listing as collateral of unrelated work, 410 lines of divergence that
    no run measured, because the gate only looked at propagations.
    """
    shas = java_shas_from_message(repo, commit)
    if shas:
        return shas, False
    log = git(repo, "log", "--format=%H", f"{commit}~1") or ""
    for line in log.split("\n"):
        if not line.strip():
            continue
        shas = java_shas_from_message(repo, line.strip())
        if shas:
            return shas, True
    return [], False


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("rust_commit", nargs="?", default="HEAD")
    p.add_argument("--java", help="morel-java commit SHA (else from message)")
    p.add_argument("--java-repo", required=True,
                   help="path to a morel-java clone that contains the "
                        "commit being measured against")
    p.add_argument("--verbose", action="store_true",
                   help="list every file, not just regressions")
    args = p.parse_args()

    rust_repo = os.getcwd()
    rust = git(rust_repo, "rev-parse", args.rust_commit)
    if rust is None:
        sys.exit(f"error: bad rust commit {args.rust_commit}")
    rust = rust.strip()
    rust_parent = git(rust_repo, "rev-parse", f"{rust}^").strip()

    local = False
    if args.java:
        shas = [args.java]
    else:
        shas, local = java_sha_for(rust_repo, rust)
    if not shas:
        sys.exit("error: no java SHA given, none in the commit message, and "
                 "no ancestor has a 'Propagates ... commit <sha>' line")
    earliest, java = java_range(args.java_repo, shas)
    if local:
        # morel-java is held still, so the only thing that can move the
        # numbers is this commit.
        java_parent = java
    else:
        java_parent = git(args.java_repo, "rev-parse",
                          f"{earliest}^").strip()

    print(f"rust  {rust[:9]}  (parent {rust_parent[:9]})")
    if local:
        print(f"java  {java[:9]}  (held still: this commit propagates "
              f"nothing, so it is measured against what its nearest "
              f"ancestor did)")
    else:
        print(f"java  {java[:9]}  (parent {java_parent[:9]})")
    print()

    # Every relative .smli path seen on either side, at either revision.
    rels = (
        script_files(rust_repo, rust, RUST_PREFIX)
        | script_files(rust_repo, rust_parent, RUST_PREFIX)
        | script_files(args.java_repo, java, JAVA_PREFIX)
        | script_files(args.java_repo, java_parent, JAVA_PREFIX)
    )

    regressions = []
    improvements = []
    accepted = []
    net_before = net_after = 0
    rows = []
    deferred = []
    for rel in sorted(rels):
        if (rel in DEFERRED
                and not file_at(rust_repo, rust, RUST_PREFIX, rel)
                and not file_at(rust_repo, rust_parent, RUST_PREFIX, rel)):
            deferred.append(rel)
            continue
        before = diff_lines(
            strip_port_only(
                file_at(rust_repo, rust_parent, RUST_PREFIX, rel),
                f"{rust_parent[:9]}:{RUST_PREFIX}{rel}"),
            file_at(args.java_repo, java_parent, JAVA_PREFIX, rel),
        )
        after = diff_lines(
            strip_port_only(
                file_at(rust_repo, rust, RUST_PREFIX, rel),
                f"{rust[:9]}:{RUST_PREFIX}{rel}"),
            file_at(args.java_repo, java, JAVA_PREFIX, rel),
        )
        net_before += before
        net_after += after
        if after > before and rel in ACCEPTED and after <= ACCEPTED[rel][0]:
            accepted.append((rel, after))
        elif after > before:
            regressions.append((rel, before, after))
        elif after < before:
            improvements.append((rel, before, after))
        rows.append((rel, before, after))

    if args.verbose:
        print(f"{'file':40} {'before':>7} {'after':>7} {'delta':>7}")
        for rel, before, after in rows:
            if before == after:
                continue
            print(f"{rel:40} {before:7} {after:7} {after - before:+7}")
        print()

    if improvements:
        print(f"converged: {len(improvements)} file(s), "
              f"{sum(b - a for _, b, a in improvements)} fewer differing lines")
    print(f"net divergence: {net_before} -> {net_after} "
          f"({net_after - net_before:+d} lines)")
    print()

    if deferred:
        print(f"deferred with Spark, not measured: {len(deferred)} file(s)")
        print()

    for rel, after in accepted:
        limit, why = ACCEPTED[rel]
        print(f"accepted divergence: {rel} ({after} of {limit} lines)")
        print(f"  {why}")
    if accepted:
        print()

    if regressions:
        print(f"FAIL: {len(regressions)} file(s) diverged further from "
              f"morel-java:")
        for rel, before, after in regressions:
            why = ("this commit diverged it" if local
                   else "java changed this; rust did not follow")
            print(f"  {rel:40} {before:7} -> {after:7} "
                  f"({after - before:+d})  -- {why}")
        return 1

    print("OK: no script file diverged further from morel-java.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
