#!/usr/bin/env python3
"""Clean, offline source check with Lean 4.8 and a prebuilt dependency cache."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", default="lean", help="Lean 4.8.0 executable")
parser.add_argument("--packages", type=Path, default=Path(".lake/packages"))
parser.add_argument("--jobs", type=int, default=2)
parser.add_argument("--statements", type=Path, help="save the exact Lean statement listing")
args = parser.parse_args()
if args.jobs < 1:
    raise SystemExit("--jobs must be positive.")
if args.statements and args.statements.exists():
    raise SystemExit("Choose a new output file for the statements.")
version = subprocess.check_output([args.lean, "--version"], text=True).strip()
print(version, flush=True)
if "version 4.8.0," not in version:
    raise SystemExit("Use the version in lean-toolchain.")
manifest = json.loads(Path("lake-manifest.json").read_text())
libs = []
for package in manifest["packages"]:
    dep = (args.packages / package["name"]).resolve()
    lib = dep / ".lake/build/lib"
    if (dep / ".git").exists():
        rev = subprocess.check_output(["git", "-C", dep, "rev-parse", "HEAD"], text=True).strip()
        if rev != package["rev"]:
            raise SystemExit(f"Wrong dependency revision for {dep.name}")
    if lib.is_dir():
        libs.append(str(lib))
    elif dep.name == "mathlib":
        raise SystemExit("Missing prebuilt mathlib. See README.md.")

selected = re.findall(r"^#check (Grid[.][^\s]+)", Path("Statements/MainTheorems.lean").read_text(), re.M)
if len(selected) != len(set(selected)):
    raise SystemExit("Duplicate theorem in the public statement index.")

proofs = Path("Proofs")
sources = sorted(proofs.rglob("*.lean")) + [Path("Statements/MainTheorems.lean"), Path("audit/Audit.lean")]
modules = {".".join(p.with_suffix("").parts[1:]): p for p in sources}
all_sources = sorted(sources + [Path("audit/Replay.lean"), Path("audit/Overlap.lean"), Path("lakefile.lean")], key=lambda path: path.as_posix())
manifest_lines = [hashlib.sha256(p.read_bytes()).hexdigest() + "  " + p.as_posix() for p in all_sources]
if manifest_lines != Path("audit/sources.sha256").read_text().splitlines():
    raise SystemExit("Lean sources differ from the recorded edition.")
deps = {}
for key, path in modules.items():
    text = path.read_text()
    if not text.strip():
        raise SystemExit(f"Empty source: {path}")
    if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool|ofReduceNat|implemented_by|extern)\b", text) and key != "Audit":
        raise SystemExit(f"Inspect forbidden declaration or tactic in {path}")
    deps[key] = set(re.findall(r"^import (Grid(?:\.\w+)*)\s*$", text, re.M))
if deps["Grid"] != set(modules) - {"Grid", "Audit", "MainTheorems"}:
    raise SystemExit("Grid.lean must import every proof module.")
if deps["Audit"] != {"Grid"} or deps["MainTheorems"] != {"Grid"}:
    raise SystemExit("Audit must import the complete library.")

start = time.monotonic()
with tempfile.TemporaryDirectory(prefix="grid-lean-") as work:
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([work, *libs]))
    def build(key):
        src = modules[key]
        target = Path(work) / src.relative_to(src.parts[0]).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run([args.lean, "-o", target, src.relative_to(src.parts[0])],
                                cwd=src.parts[0], text=True, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode or "warning:" in result.stdout or not target.exists():
            raise SystemExit(f"Check failed in {src}\n{result.stdout}")
        if key == "Audit" and f"Grid modules {len(modules)-2}," not in result.stdout:
            raise SystemExit(f"Audit scope mismatch\n{result.stdout}")
        if key == "MainTheorems":
            expected = selected
            found = re.findall(r"^(Grid[.][^\s]+)", result.stdout, re.M)
            if not expected or expected != found:
                raise SystemExit(f"Statement scope mismatch in {src}")
            if result.stdout != Path("audit/result-types.txt").read_text():
                raise SystemExit("Statement types differ from the recorded edition.")
            if args.statements:
                with args.statements.open("x", encoding="utf-8") as listing:
                    listing.write(result.stdout)
            return f"Inspected {len(expected)} named statements."
        return result.stdout
    pending, done, running = set(modules), set(), {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            for key in sorted(pending):
                if len(running) >= args.jobs:
                    break
                if deps[key] <= done:
                    running[pool.submit(build, key)] = key
                    pending.remove(key)
            if not running:
                raise SystemExit(f"Missing dependency or cycle: {sorted(pending)}")
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                key = running.pop(future)
                result = future.result()
                done.add(key)
                digest = hashlib.sha256(modules[key].read_bytes()).hexdigest()
                print(f"{len(done)}/{len(modules)} OK {key} {digest}", flush=True)
                if result.strip():
                    print(result.strip(), flush=True)
    # Reuse only the fresh objects. Each check starts in a separate Lean process.
    for path in (Path("audit/Overlap.lean"), Path("audit/Replay.lean")):
        result = subprocess.run([args.lean, path], text=True, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode or "warning:" in result.stdout:
            raise SystemExit(f"Check failed in {path}\n{result.stdout}")
        if path.stem == "Replay" and "Replay passed at trust level 0" not in result.stdout:
            raise SystemExit(f"Replay did not finish\n{result.stdout}")
        print(result.stdout.strip(), flush=True)
print(f"Verified in {time.monotonic()-start:.1f} seconds.", flush=True)
