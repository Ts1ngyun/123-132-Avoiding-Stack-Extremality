#!/usr/bin/env python3
"""Rebuild the M06 proof and reproduce its finite tables in a temporary directory."""
import argparse
import csv
import io
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile

PROJECT = Path(__file__).resolve().parents[1] / "research" / "M06-extremal-stack-sorting"
LEAN = PROJECT / "lean"
EXPERIMENTS = PROJECT / "experiments"
EXPECTED = EXPERIMENTS / "expected"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RELEASE = "leanprover/lean4:v4.19.0"


def require(test, description):
    if not test:
        raise SystemExit("CHECK FAILED: " + description)


def run(args, **kwargs):
    proc = subprocess.run(args, capture_output=True, text=True, **kwargs)
    if proc.returncode:
        raise SystemExit(f"{args[0]} exited with {proc.returncode}\n{proc.stdout}{proc.stderr}")
    return proc


def check_lean(build):
    executable = os.environ.get("LEAN") or shutil.which("lean")
    require(executable, "install the pinned toolchain and put lean on PATH, or set LEAN")
    require((LEAN / "lean-toolchain").read_text().strip() == RELEASE, "unexpected toolchain pin")
    version = run([executable, "--version"], cwd=LEAN).stdout.strip()
    print(version, flush=True)
    require(re.search(r"version 4\.19\.0,", version), "Lean 4.19.0 required")

    cache = build / "olean"
    cache.mkdir()
    env = dict(os.environ, LEAN_PATH=str(cache))
    sources = {path.stem: path.read_text() for path in sorted(LEAN.glob("*.lean"))}
    require(len(sources) == 17, "expected 17 proof modules")
    imports = {name: set(re.findall(r"^import (\w+)\s*$", src, re.M))
               for name, src in sources.items()}
    public_decl = re.compile(r"^(?:@\[[^\n]*?\]\s+)?(?:theorem|lemma)\s+([\w.']+)", re.M)
    declarations = []
    done = {"Std"}
    while set(sources) - done:
        ready = sorted(name for name in sources if name not in done and imports[name] <= done)
        require(ready, "unresolved module imports")
        for name in ready:
            print("Building", name, flush=True)
            proc = run([executable, "-o", str(cache / (name + ".olean")), name + ".lean"],
                       cwd=LEAN, env=env)
            output = proc.stdout + proc.stderr
            require(not re.search(r"warning:|error:|\bsorryAx\b", output), output)
            require(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|unsafe|axiom)\b", sources[name]),
                    "unexpected proof placeholder, axiom or trusted evaluator in " + name)
            (namespace,) = re.findall(r"^namespace (\S+)", sources[name], re.M)
            declarations.extend(namespace + "." + d for d in public_decl.findall(sources[name]))
            done.add(name)
    require(len(declarations) == len(set(declarations)) == 208, "public declaration coverage")
    queries = ["import ZhangOriginal"]
    for name in declarations:
        queries.extend(["#check @" + name, "#print axioms " + name])
    queries.append((PROJECT / "verification" / "examples.lean.inc").read_text())
    src = build / "CheckStatements.lean"
    src.write_text("\n".join(queries) + "\n")
    proc = run([executable, str(src)], cwd=LEAN, env=env)
    output = proc.stdout + proc.stderr
    require(not re.search(r"warning:|error:|\bsorryAx\b", output), "unclean final theorem queries")
    reports = {name: set(filter(None, re.split(r"[,\s]+", deps)))
               for name, deps in re.findall(
                   r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)}
    require(set(reports) == set(declarations), "incomplete kernel axiom reports")
    for name, deps in sorted(reports.items()):
        require(deps <= ALLOWED, "unexpected axioms for " + name)
        print(name, "axioms:", ", ".join(sorted(deps)) or "(none)")
    print("PASS 17 modules, 208 public theorem types and axiom closures, direct semantic examples.",
          flush=True)


def table(text):
    return list(csv.DictReader(io.StringIO(text), delimiter="\t"))


def same(actual, file):
    require(actual.splitlines() == (EXPECTED / file).read_text().splitlines(), file)
    print("PASS", file, flush=True)


def verify_manuscript(rows, ordinary, depths):
    tex = (PROJECT / "manuscript" / "paper.tex").read_text()
    body = tex.split(r"\label{tab:counts}")[1].split(r"\midrule")[1].split(r"\bottomrule")[0]
    entries = [list(map(int, row.split("&"))) for row in body.replace(r"\,", "").split(r"\\") if row.strip()]
    require([row[0] for row in entries] == list(range(1, 9)), "all eight manuscript rows")
    for m, odd, even, quotient in entries:
        a, b = rows[2*m-2:2*m]
        require((odd, even) == (int(a["ordinary_max"]), int(b["ordinary_max"])), f"ordinary counts m={m}")
        require(quotient == int(a["max_words"]) == int(b["max_words"]), f"quotient count m={m}")
        require(even == (m+1)*odd, f"ratio m={m}")
    for n, row in enumerate(ordinary, 1):
        lifted = [x*int(rows[n-1]["lifts_each"]) for x in depths[n]]
        require(list(map(int, row["depth_histogram_0_up"].split(","))) == lifted,
                f"ordinary and lifted depth histograms n={n}")
    print("PASS manuscript table (8 pairs) and both full depth distributions (orders 1 through 10).")


def check_experiments(build):
    cxx = os.environ.get("CXX") or "c++"
    print("Python", platform.python_version(), flush=True)
    print(run([cxx, "--version"]).stdout.splitlines()[0], flush=True)
    run_py = lambda name: run([sys.executable, str(EXPERIMENTS / name)]).stdout
    same(run_py("check_boundary.py"), "boundary.tsv")
    audit = json.loads(run_py("audit_zhang.py"))
    require(audit == json.loads((EXPECTED / "zhang_checks.json").read_text()), "direct projection and grammar")
    print("PASS", json.dumps(audit, sort_keys=True), flush=True)

    def compile_program(source):
        path = EXPERIMENTS / source
        exe = str(build / path.stem)
        run([cxx, "-std=c++17", "-O3", str(path), "-o", exe])
        return exe

    same(run([compile_program("paired_depth.cpp")]).stdout, "paired_depth_results.csv")
    census = compile_program("M06_census.cpp")
    expected = (EXPECTED / "M06_census.tsv").read_text().splitlines()[1:]
    require([int(row.split()[1]) for row in expected] == list(range(3, 17)), "paired quotient lengths")
    for line in expected:
        k, n, total, depth, maximal, grammar, suffix = map(int, line.split())
        actual = list(map(int, run([census, str(k), str(n)]).stdout.split()))
        require(actual == [k, n, total, 2*k, maximal, 0, 0] and actual == list(map(int, line.split())),
                f"paired quotient n={n}")
    print("PASS paired quotient census through order 16.", flush=True)
    ordinary = run([compile_program("independent/ordinary.cpp")]).stdout
    same(ordinary, "independent-ordinary.tsv")
    quotient = run([compile_program("independent/quotient.cpp")])
    same(quotient.stdout, "independent-quotient.tsv")
    same(quotient.stderr, "independent-depths.tsv")
    same(run([compile_program("independent/rotation.cpp")]).stdout, "independent-rotation.tsv")
    rows = table(quotient.stdout)
    require(all(int(v) == 0 for r in rows for k, v in r.items() if k.endswith("_err")),
            "independent quotient errors")
    depths = {n: hist for n, *hist in (map(int, line.split()) for line in quotient.stderr.splitlines()[1:])}
    verify_manuscript(rows, table(ordinary), depths)
    print("PASS",sum(int(row["permutations"]) for row in table(ordinary)), "ordinary inputs;",
          sum(int(row["words"]) for row in rows), "quotient inputs.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--lean-only", action="store_true", help="rebuild Lean and query every public theorem")
    modes.add_argument("--experiments-only", action="store_true", help="replay both finite enumerations")
    args = parser.parse_args()
    print("M06 verification on", platform.system(), platform.machine(), flush=True)
    with tempfile.TemporaryDirectory(prefix="m06-verification-") as directory:
        build = Path(directory)
        if not args.experiments_only:
            check_lean(build)
        if not args.lean_only:
            check_experiments(build)
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
