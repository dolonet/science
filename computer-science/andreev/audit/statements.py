"""Match the index to declarations in Lean, then check their types and proof terms."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
from typing import NamedTuple

from . import AUDIT, DIAGNOSTIC, ROOT, check_axioms, require


class Result(NamedTuple):
    label: str
    module: str
    digest: str
    references: list[str]


def read_index(sources, declared):
    results = {}
    locations = {}
    rows = (AUDIT / "result-types.tsv").read_text(encoding="utf-8").splitlines()[1:]
    for row in rows:
        tag, name, module, digest, refs = row.split("\t")
        require(name not in results and name in declared, f"Unexpected result {name}")
        results[name] = Result(tag, module, digest, refs.split())
        key = name.removeprefix("Andreev.Paper.")
        lines = sources[module].read_text(encoding="utf-8").splitlines()
        hits = [i for i, t in enumerate(lines, 1) if re.match(rf"theorem {re.escape(key)}\b", t)]
        require(len(hits) == 1, f"Expected one declaration of {name} in {module}")
        locations[name] = (module, hits[0])

    main = sources["MainTheorems"].read_text(encoding="utf-8")
    order = re.findall(r"^#check (\S+)$", main, re.M)
    bridges = ["Andreev.Paper." + x for x in ("endToEnd", "compile", "Compiled.reduces")]
    require(list(results) == order + bridges, "Unexpected theorem order in MainTheorems")
    index = (ROOT / "STATEMENTS.md").read_text(encoding="utf-8")
    details = (ROOT / "PROOFS.md").read_text(encoding="utf-8").split("\n## ")[1:]
    table = [line for line in index.splitlines() if line.startswith("[") and " | " in line]
    require(len(table) == len(details) == len(order) == 35, "Expected 35 numbered results")

    def link(name):
        module, line = locations[name]
        return f"{sources[module].relative_to(ROOT).as_posix()}#L{line}"

    counts = Counter()
    paths = {f.relative_to(ROOT).as_posix(): m for m, f in sources.items()}
    for name, row, detail in zip(order, table, details, strict=True):
        key = name.removeprefix("Andreev.Paper.")
        kind = key.rstrip("0123456789")
        counts[kind] += 1
        title = f"{kind.title()} {counts[kind]}"
        require(key == title.lower().replace(" ", ""), f"Unexpected number for {name}")
        anchor = title.lower().replace(" ", "-")
        code, description = row.split(" | ")
        caption = detail.split("[", 1)[1].split("]", 1)[0]
        prefix = f"[{title} · {caption}](PROOFS.md#{anchor}). "
        require(description.startswith(prefix) and len(description) > len(prefix), f"Check row for {name}")
        require(code == f"[`{key}`]({link(name)})", f"Incorrect theorem link for {name}")
        require(detail.startswith(f"{title}\n\n[{caption}]({link(name)}). "), f"Check guide for {name}")
        bullets = [s for s in detail.splitlines() if s.startswith("- ")]
        require(bullets, f"Missing supporting results for {name}")
        for item in bullets:
            hit = re.fullmatch(r"- \[`([\w.]+)`\]\(([\w/.]+\.lean)#L([0-9]+)\)", item)
            require(hit and hit[1] in declared and hit[2] in paths, f"Invalid link {item}")
            n, path, number = hit.groups()
            m, line = paths[path], int(number)
            body = sources[m].read_text(encoding="utf-8").splitlines()
            require(0 < line <= len(body) and n.split(".")[-1] in body[line-1], f"Check line for {n}")
            require(locations.setdefault(n, (m, line)) == (m, line), f"Conflicting locations for {n}")
    require(counts == dict(theorem=8, lemma=18, corollary=5, proposition=4), "Incorrect result counts")
    for name in bridges:
        key = name.removeprefix("Andreev.Paper.")
        require(f"[`{key}`]({link(name)})" in index, f"Check link to {name}")
    require(len(locations) == 38 + 137, "Unexpected number of supporting declarations")
    return results, locations


def probe(results, locations):
    """Ask the elaborator for declaration ranges, types, dependencies and axioms."""
    yield "import EntryPoints"
    yield from ("#check " + n for n in locations if n not in results)
    yield from ("set_option pp." + option + " true" for option in
                ("funBinderTypes", "piBinderTypes", "letVarTypes", "deepTerms", "proofs"))
    yield from ("#check " + n for n in results)
    yield from ("#print axioms " + n for n in results)
    yield """open Lean
set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
run_cmd do
  let env ← Lean.getEnv
  let names : List Name := ["""
    yield "    " + ",\n    ".join("``" + n for n in locations) + "]"
    yield f"  let numResults := {len(results)}"
    yield r'''  for n in names do
    let some i := env.getModuleIdxFor? n | throwError m!"Missing {n}"
    let m := env.header.moduleNames[i.toNat]!
    let some r ← findDeclarationRanges? n | throwError m!"Missing position for {n}"
    IO.println s!"Location {n} {m} {r.selectionRange.pos.line}"
  for n in names.take numResults do
    let some (.thmInfo info) := env.find? n | throwError m!"Missing theorem {n}"
    let some i := env.getModuleIdxFor? n | throwError m!"Missing module for {n}"
    let m := env.header.moduleNames[i.toNat]!
    let refs := info.value.getUsedConstantsAsSet.toList.map Name.toString
    let shape := (reprStr info.type).replace "\n" " "
    IO.println ("Result\t" ++ n.toString ++ "\t" ++ m.toString ++ "\t" ++
      String.intercalate " " refs ++ "\t" ++ shape)'''


def check_results(output, results):
    """Use the same comparison on the compiled and reconstructed environments."""
    seen, lines = set(), []
    for line in output.splitlines():
        if not line.startswith("Result\t"):
            lines.append(line)
            continue
        _, name, module, refs, shape = line.split("\t", 4)
        require(name in results and name not in seen, f"Unexpected result {name}")
        seen.add(name)
        expected = results[name]
        require(module == expected.module, f"Unexpected module for {name}")
        require(sha256(shape.encode()).hexdigest() == expected.digest, f"Changed type of {name}")
        missing = set(expected.references) - set(refs.split())
        require(not missing, f"Missing proof references in {name}: {sorted(missing)}")
    require(seen == results.keys(), f"Missing theorems {sorted(results.keys() - seen)}")
    report = "\n".join(lines)
    require(not DIAGNOSTIC.search(report), "Unexpected diagnostics from Lean")
    return report


def run(lean, work, env, args, log):
    command = [lean, "-j2", *args]
    proc = subprocess.run(command, cwd=work, env=env, encoding="utf-8", stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    (work / log).write_text(proc.stdout, encoding="utf-8")
    require(not proc.returncode, f"Lean failed. See {work / log}")
    return proc.stdout


def verify(lean, work, env, results, locations):
    path = work / "CheckStatements.lean"
    path.write_text("\n".join(probe(results, locations)) + "\n", encoding="utf-8")
    output = run(lean, work, env, [path], "CheckStatements.log")
    report = check_results(output, results)
    found = re.findall(r"^Location (\S+) (\S+) (\d+)$", report, re.M)
    require(len(found) == len(locations), "Incomplete declaration ranges")
    for name, mod, line in found:
        require(locations.get(name) == (mod, int(line)), f"Unexpected source line for {name}")
    require({n for n, _, _ in found} == locations.keys(), "Missing declaration ranges")
    require(check_axioms(report, len(results), path) == results.keys(), "Missing axiom reports")
    (work / "Statements.txt").write_text(report + "\n", encoding="utf-8")
    refs = sum(len(r.references) for r in results.values())
    print(f"Checked {len(locations)} declaration locations, {len(results)} types and {refs} proof references.")


def replay(lean, work, modules, libs, results):
    """Read the compiler's Init before making project objects available to the driver."""
    expected = {Path(*name.split(".")).with_suffix(".olean") for name in modules}
    found = {f.relative_to(libs[0]) for f in libs[0].rglob("*.olean")}
    require(found == expected, "Unexpected set of compiled project modules")
    index = work / "modules.txt"
    index.write_text("\n".join(modules) + "\n")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    print("Replaying the 38 results and their dependencies from an empty environment...", flush=True)
    audit = work / "audit"
    args = ["--run", audit / "FromEmpty.lean", index, audit / "result-types.tsv", *libs]
    output = run(lean, work, env, args, "FromEmpty.log")
    report = check_results(output, results)
    roots = re.findall(r"^Replayed (Andreev\.Paper\.\S+), axioms ", report, re.M)
    require(roots == list(results), "Incomplete replay")
    lines = report.splitlines()
    for message in (
        "Start: 0 constants, 0 modules, trust level 0",
        "Kernel rejected unchanged Andreev.Paper.endToEnd with missing proof Andreev.Paper.compile",
        "Kernel accepted Andreev.Paper.compile and then the identical Andreev.Paper.endToEnd proof",
    ):
        require(message in lines, f"Missing replay check: {message}")
        print(message)
    require(lines[-1].startswith("Kernel replayed 38 results. Target environment has ")
            and "0 imports, trust level 0," in lines[-1], "Unexpected final environment")
    print(lines[-1])
