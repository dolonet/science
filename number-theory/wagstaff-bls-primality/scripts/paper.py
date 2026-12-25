"""Check the decimal appendix, printed PARI/GP code and optionally the PDF text."""
import argparse
import re
import subprocess
from pathlib import Path

from inputs import groups
from verify_bls import require

TEX = Path(__file__).resolve().parents[1] / "paper" / "wagstaff_bls_primality_v2.0.tex"
START, END = "% BEGIN CERTIFICATES", "% END CERTIFICATES"


def appendix(short):
    blocks = []
    for p, qs in short.items():
        # Keep a single number across multiple lines only when needed.
        lines = [""]
        for i, q in enumerate(qs):
            word = str(q) + ("," if i + 1 < len(qs) else "")
            if lines[-1] and len(lines[-1]) + 1 + len(word) > 85:
                lines.append("")
            while len(word) > 85:
                lines[-1] += word[:80]
                word = word[80:]
                lines.append("")
            lines[-1] = (lines[-1] + " " + word).lstrip()
        blocks.extend([r"\par\medskip\noindent\textbf{Index " + str(p) + "}",
                       r"\begin{verbatim}", *lines, r"\end{verbatim}"])
    return "\n" + "\n".join(blocks) + "\n"


def verify_pdf(pdf, short):
    raw = subprocess.check_output(["pdftotext", "-layout", pdf, "-"], text=True)
    for p, qs in short.items():
        marker = f"Index {p}"
        require(raw.count(marker) == 1, f"missing or repeated PDF marker {marker}")
        section = re.split(r"Index |References|\f", raw.split(marker)[1], maxsplit=1)[0]
        require("".join(section.split()) == ",".join(map(str, qs)),
                f"decimal discrepancy or page break in PDF at {p}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh only the appendix")
    parser.add_argument("--pdf", type=Path, help="check the typeset decimal entries with pdftotext")
    parser.add_argument("--gp", action="store_true", help="run the printed function in PARI/GP")
    args = parser.parse_args()
    short, _, _ = groups()
    tex = TEX.read_text()
    before, rest = tex.split(START)
    actual, after = rest.split(END)
    expected = appendix(short)
    if args.write:
        TEX.write_text(before + START + expected + END + after)
    else:
        require(actual == expected, "stale decimal appendix")
    if args.pdf:
        verify_pdf(args.pdf, short)
    if args.gp:
        code = before.split(r"\begin{verbatim}")[1].split(r"\end{verbatim}")[0]
        cases = "\n".join(f"print(check({p},[2,{','.join(map(str, qs))}]))"
                          for p, qs in short.items())
        proc = subprocess.run(["gp", "-fq", "-s", "67108864"], text=True, capture_output=True,
                              input="default(nbthreads,1)\n" + code + cases + "\n", timeout=180)
        require(proc.returncode == 0 and not proc.stderr and proc.stdout.splitlines() == ["1"]*3,
                f"GP rejected the printed check: {proc.stdout} {proc.stderr}")
        print("PARI/GP: three positive verdicts from the printed function")
    print("All 60 odd entries agree with the archived selection" +
          (" including PDF text" if args.pdf else ""))


if __name__ == "__main__":
    main()
