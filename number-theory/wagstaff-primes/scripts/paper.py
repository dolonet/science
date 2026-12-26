"""Check the article, the standalone PARI/GP program and the exact printed inputs."""

import argparse
import json
from pathlib import Path
import re
import subprocess
from verify_bls import CASES, require, unique_object
from tables import JSON, TEX, ROOT, check_table, lists, shorter_lists

GP = ROOT / "certificates.gp"
START, END = "% BEGIN CERTIFICATES", "% END CERTIFICATES"


def vectors(records):
    # GP ignores newlines inside braces. Keep each integer on one line where possible.
    blocks = []
    for d in records:
        lines = ["{L" + str(d["p"]) + " = ["]
        for j, q in enumerate(d["primes"]):
            s = q + ("," if j + 1 < len(d["primes"]) else "];}")
            if len(lines[-1]) + len(s) + 1 > 89 and j:
                lines.append("")
            lines[-1] += (" " if lines[-1] and j else "") + s
            while len(lines[-1]) > 89:
                a = lines.pop()
                n = 80 if len(a) > 160 else (len(a) + 1) // 2
                lines.extend([a[:n], a[n:]])
        blocks.append("\n".join(lines))
    return "\n\n".join(blocks)


def supplements(rows):
    blocks = []
    for row in rows:
        p, take = row["p"], row["take"]
        added = ", ".join(row["append"])
        blocks.append(f"{{S{p} = concat(L{p}[1..{take}],\n [{added}]);}}")
    return "\n".join(blocks)


def extract(raw):
    text = re.sub(r"\s+", "", raw)
    pairs = re.findall(r"\{L([0-9]+)=\[([0-9,]+)\];\}", text)
    require(
        [p for p, _ in pairs] == list(map(str, CASES)),
        "missing, repeated or malformed vector",
    )
    return [items.split(",") for _, items in pairs]


def check_pdf(path, records, code, additions):
    raw = subprocess.check_output(["pdftotext", "-layout", path, "-"], text=True)
    require(extract(raw) == [d["primes"] for d in records], "PDF decimal mismatch")
    plain = re.sub(r"\s+", "", raw)
    require(plain.count(re.sub(r"\s+", "", additions)) == 1, "PDF supplement mismatch")
    require(plain.count(re.sub(r"\s+", "", code)) == 1, "PDF code mismatch")
    rows = [
        line.split()
        for line in raw.splitlines()
        if re.fullmatch(r"\s*(?:\d+\s+){5}\d+\s*", line)
    ]
    require(rows == [list(map(str, d["table"])) for d in records], "PDF table mismatch")
    require(
        plain.count("UseofgenerativeAI.") == 1
        and plain.index("UseofgenerativeAI.") < plain.index("References"),
        "AI disclosure",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write",
        action="store_true",
        help="refresh TeX vectors, GP and data/parity.json",
    )
    parser.add_argument(
        "--pdf", type=Path, help="compare the typeset vectors, table and code"
    )
    parser.add_argument(
        "--gp", action="store_true", help="execute the GP file and check every output"
    )
    args = parser.parse_args()
    records = lists()
    tex = TEX.read_text()
    check_table(tex, records)
    before, rest = tex.split(START)
    actual, after = rest.split(END)
    short = shorter_lists(records)
    additions = supplements(short)
    inputs = vectors(records) + "\n\n" + additions
    expected = (
        "\n" + r"\begin{verbatim}" + "\n" + inputs + "\n" + r"\end{verbatim}" + "\n"
    )
    require(extract(inputs) == [r["primes"] for r in records], "decimal rendering")
    code = after.split(r"\begin{verbatim}")[1].split(r"\end{verbatim}")[0].strip()
    program = inputs + "\n\n" + code + "\n"
    if args.write:
        TEX.write_text(before + START + expected + END + after)
        GP.write_text(program)
        JSON.write_text(json.dumps(records, indent=2) + "\n")
    else:
        require(actual == expected, "TeX vectors")
        require(program == GP.read_text(), "PARI/GP code")
        require(
            records == json.loads(JSON.read_text(), object_pairs_hook=unique_object),
            "JSON data",
        )
    if args.pdf:
        check_pdf(args.pdf, records, code, additions)
    if args.gp:
        run = subprocess.run(
            ["gp", "-fq", "-s", "134217728"],
            text=True,
            capture_output=True,
            input=program,
            timeout=360,
        )
        require(run.returncode == 0 and not run.stderr, run.stderr)
        require(
            [json.loads(r) for r in run.stdout.splitlines()]
            == [d["table"] for d in records + short],
            "unexpected GP output",
        )
        print(run.stdout.strip())
    print(
        "All 58 archived entries, three new primes, printed table and PARI/GP code agree"
        + (" including PDF text" if args.pdf else "")
    )


if __name__ == "__main__":
    main()
