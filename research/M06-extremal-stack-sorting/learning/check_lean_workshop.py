"""Rebuild the frozen Lean sources and check the exercises against that build."""
from pathlib import Path
import os
import shutil
import re
import subprocess
import tempfile

learning = Path(__file__).resolve().parent
source = learning.parent / "lean"
lean = os.environ.get("LEAN")
if not lean and shutil.which("elan"):
    lean = subprocess.check_output(["elan", "which", "lean"], cwd=source, text=True).strip()
if not lean:
    lean = shutil.which("lean")
if not lean:
    raise SystemExit("Install Lean 4.19.0 with elan, or set LEAN.")
version = subprocess.check_output([lean, "--version"], text=True).strip()
print(version, flush=True)
if not re.search(r"\bversion 4\.19\.0(?:,|\s|\))", version):
    raise SystemExit("This workshop targets Lean 4.19.0.")
modules = [
    "ExtremalStack", "StackMachine", "PrefixPruning", "HighFactor",
    "RecordSuffix", "RecordMotion", "TargetPositions", "MidpointTime",
    "ExtremalTime", "MaximalBijection", "OrdinaryBijection", "PeriodicTargets",
    "MaximalWitness", "ZhangCounting", "ZhangStructure", "ClassicalGuardAudit",
    "ZhangOriginal",
]
with tempfile.TemporaryDirectory(prefix="m06_workshop_") as cache:
    env = dict(os.environ, LEAN_PATH=cache)
    for file in [*(source / (m + ".lean") for m in modules), learning / "LeanWorkshop.lean"]:
        print(f"Checking {file.name}", flush=True)
        proc = subprocess.run([lean, "-o", str(Path(cache) / (file.stem + ".olean")), file.name],
                              cwd=file.parent, env=env, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        print(proc.stdout, end="", flush=True)
        if proc.returncode or "warning:" in proc.stdout or "sorryAx" in proc.stdout:
            raise SystemExit(f"Unclean build in {file.name}")
print("17 source modules and LeanWorkshop.lean checked.")
