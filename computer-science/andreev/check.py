#!/usr/bin/env python3
"""Check the index, rebuild every proof, test mutations and replay the results."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from audit import AUDIT, DIAGNOSTIC, ROOT, check_axioms, require, statements

INPUTS = {
    "lean-toolchain": "61561b06f5587e027815fac8f59bf6ca160dfbf3f7372fc6297664acfd85b8c0",
    "lakefile.lean": "66bb43a5f5c84a2d1941e1b6c7668cba86927f3f4a4150b269c14f2384f5321c",
    "lake-manifest.json": "06021c3ef48e23be1837ba6b2e187a40c7900fddb44daf10b6b5ca072eda55e8",
    "audit/sources.sha256": "6c8dff9af800a0ac533bc605c702c1c45f2d3475a2526663aab334853b44c50d",
    "audit/declarations.txt": "21ac64d77e286bdd0d83ef91097dd7ec318e03d92b7203b13908776c9fd48b12",
    "audit/result-types.tsv": "948b9e3ef5dffbe9ac93cfaab850909abb90c4a26da3f1f198aa5a46bc1f814b",
    "audit/mutations.json": "ba112662b069afdf94c23d7f427cfbeb2aa553a0778c67132fcae82ea8fb3ae5",
}
BANNED = re.compile(
    r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|extern|run_tac)\b|^opaque\s", re.M
)
BAD_CONTROL = re.compile(
    r"unknown module|unknown package|unknown identifier|unexpected token|"
    r"object file .* does not exist|maximum number of heartbeats|stack overflow|"
    r"failed to synthesize.*OfNat|out of memory|internal exception", re.I
)


def check_digest(path, digest):
    require(path.is_file() and sha256(path.read_bytes()).hexdigest() == digest,
            f"Missing or modified file: {path}")


def read_sources():
    for path, digest in INPUTS.items():
        check_digest(ROOT / path, digest)
    sources, hashes, drivers = {}, {}, {}
    inventory = (AUDIT / "sources.sha256").read_text(encoding="utf-8").splitlines()
    for entry in inventory:
        digest, path = entry.split("  ")
        file = ROOT / path
        check_digest(file, digest)
        if file.name in {"FromEmpty.lean", "ReplayCheck.lean"}:
            drivers[file] = digest
            continue
        parts = file.relative_to(ROOT).with_suffix("").parts
        module = ".".join(parts[2:] if parts[0] == "Proofs" else parts[1:])
        require(module not in sources, f"Duplicate module {module}")
        require(not BANNED.search(file.read_text(encoding="utf-8")), f"Forbidden declaration or proof bypass in {file}")
        sources[module], hashes[module] = file, digest
    actual = {f for d in ("Statements", "Proofs", "audit") for f in (ROOT / d).rglob("*.lean")}
    require(actual == set(sources.values()) | drivers.keys() and len(sources) == 2198,
            "The set of project modules has changed")
    for name in ("declarations.txt", "result-types.tsv"):
        drivers[AUDIT / name] = INPUTS[f"audit/{name}"]
    return dict(sorted(sources.items())), hashes, drivers


def environment(packages):
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    lean = Path(prefix).resolve() / "bin/lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    require(version.startswith("Lean (version 4.8.0,"), f"Expected Lean 4.8.0, found {version}")
    print(version)
    paths = []
    for package in json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]:
        source = packages / package["name"]
        require((source / ".git").exists(), f"Missing {source}. Run 'lake exe cache get' first.")
        git = ["git", "-C", source]
        rev = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
        require(rev == package["rev"], f"Wrong revision in {source}")
        require(subprocess.run([*git, "diff", "--quiet", "HEAD", "--"]).returncode == 0,
                f"Modified dependency {source}")
        lib = source / ".lake/build/lib"
        if lib.is_dir():
            paths.append(lib)
    return lean, sorted(paths)


def source_path(module):
    return Path(*module.split(".")).with_suffix(".lean")


def prepare(lean, libs, work, sources, hashes, drivers):
    # Keep the replay programs and inventories beside the exact inputs they check.
    (work / "audit").mkdir()
    for file, digest in drivers.items():
        dest = work / "audit" / file.name
        shutil.copyfile(file, dest)
        check_digest(dest, digest)
    graph = TopologicalSorter()
    for module, file in sources.items():
        path = work / source_path(module)
        path.parent.mkdir(exist_ok=True, parents=True)
        (work / "lib" / source_path(module).parent).mkdir(exist_ok=True, parents=True)
        shutil.copyfile(file, path)
        check_digest(path, hashes[module])
        imports = set(re.findall(r"^import\s+([\w.]+)", path.read_text(encoding="utf-8"), re.M))
        graph.add(module, *sorted(imports & sources.keys()))
        for name in imports - sources.keys():
            obj = source_path(name).with_suffix(".olean")
            if name.startswith("Init.") and (lean.parent.parent / "lib/lean" / obj).is_file():
                continue
            require(name.startswith("Mathlib.") and any((lib / obj).is_file() for lib in libs),
                    f"Missing {name} for {module}. Fetch the pinned mathlib cache first.")
    graph.prepare()
    return graph


def build(lean, work, env, graph, sources, controls, jobs):
    def run(path, *args):
        process = subprocess.run([lean, "-j2", *args, path], cwd=work, env=env, encoding="utf-8",
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
        log = work / path.with_suffix(".log")
        log.write_text(process.stdout, encoding="utf-8")
        return process.returncode, process.stdout, log

    def compile_module(module):
        file = source_path(module)
        obj = work / "lib" / file.with_suffix(".olean")
        status, output, log = run(file, "-o", obj)
        require(status == 0 and not DIAGNOSTIC.search(output) and obj.is_file() and obj.stat().st_size,
                f"Failed to compile {module}. See {log}")
        count = len(re.findall(r"^#print axioms ", (work / file).read_text(encoding="utf-8"), re.M))
        return check_axioms(output, count, module)

    def negative(item):
        i, (module, good, bad) = item
        original = (work / source_path(module)).read_text(encoding="utf-8")
        # Multiple controls may use the same source. Keep every changed file and log.
        file = Path(f"Wrong{i}_{module}.lean")
        (work / file).write_text(original.replace(good, bad, 1), encoding="utf-8")
        status, output, log = run(file)
        error = re.search(rf"^{re.escape(str(file))}:\d+:\d+: error: .*", output, re.M)
        require(status == 1 and error and not BAD_CONTROL.search(output),
                f"Expected a failed proof for control {i} in {module}. See {log}")
        return error[0]

    done, busy, audited = 0, {}, set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            for module in graph.get_ready():
                busy[pool.submit(compile_module, module)] = module
            for future in wait(busy, return_when=FIRST_COMPLETED).done:
                module = busy.pop(future)
                audited.update(future.result())
                graph.done(module)
                done += 1
                if done % 100 == 0 or done == len(sources):
                    print(f"Compiled {done}/{len(sources)} modules", flush=True)
        (work / "audited.txt").write_bytes("".join(n + "\n" for n in sorted(audited)).encode())
        require((work / "audited.txt").read_bytes() == (work / "audit/declarations.txt").read_bytes(),
                f"Unexpected audited names. See {work / 'audited.txt'}")
        with (work / "rejections.txt").open("w", encoding="utf-8") as out:
            for i, error in enumerate(pool.map(negative, enumerate(controls, 1)), 1):
                print(error, file=out)
                if i % 200 == 0 or i == len(controls):
                    print(f"Rejected {i}/{len(controls)} mutations", flush=True)
    return audited


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index-only", action="store_true", help="check files and links without Lean")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="directory of pinned Lake packages with compiled libraries")
    parser.add_argument("--jobs", type=int, default=3, help="parallel Lean processes (default 3)")
    args = parser.parse_args()
    require(args.jobs > 0, "Use at least one job")
    sources, hashes, drivers = read_sources()
    declared = set((AUDIT / "declarations.txt").read_text(encoding="utf-8").splitlines())
    controls = json.loads((AUDIT / "mutations.json").read_text(encoding="utf-8"))
    for module, good, bad in controls:
        require(module in sources and good and good != bad and good in sources[module].read_text(encoding="utf-8"),
                f"Invalid control for {module}")
    results, locations = statements.read_index(sources, declared)
    print(f"Checked {len(sources)} sources and the index of 35 numbered results.")
    if args.index_only:
        return

    lean, packages = environment(args.packages.resolve())
    work = Path(tempfile.mkdtemp(prefix="andreev-"))
    libs = [work / "lib", *packages]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)))
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    print(f"Work directory: {work}", flush=True)
    graph = prepare(lean, packages, work, sources, hashes, drivers)
    audited = build(lean, work, env, graph, sources, controls, args.jobs)
    for name, digest in hashes.items():
        check_digest(work / source_path(name), digest)
    require(audited == declared, "Audited names changed")
    print("Replaying project theorems against the pinned libraries...", flush=True)
    replay_args = ["--run", work / "audit/ReplayCheck.lean", *sources]
    report = statements.run(lean, work, env, replay_args, "ReplayCheck.log")
    require(f"Kernel replay: {len(sources)} modules;" in report and not DIAGNOSTIC.search(report),
            "Incomplete project replay")
    print(report, end="")
    statements.verify(lean, work, env, results, locations)
    statements.replay(lean, work, sources, libs, results)
    print(f"PASS: {len(sources)} modules, {len(audited)} declarations, {len(controls)} negative controls, "
          "35 numbered results and 3 connecting theorems.")


if __name__ == "__main__":
    main()
