"""Run the finite checks. Compare complete outputs or record a new full run."""
from argparse import ArgumentParser
from datetime import datetime, timezone
from difflib import unified_diff
from pathlib import Path
from platform import python_version
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
SAVED = HERE / 'outputs'
CASES = ('check_tables.py', 'check_windows.py', 'check_grid.py', 'check_differences.py', 'check_extensions.py',
         'check_wide.py', 'verify_table.py', 'check_dictionary_distance.py', 'check_axes.py', 'check_refinements.py',
         'check_invariance.py', 'check_shortest.py', 'check_gap.py', 'check_candidates.py')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true', help='replace reference outputs after a full run')
    parser.add_argument('programs', nargs='*', help='check names, e.g. check_tables.py')
    args = parser.parse_args()
    if args.record and args.programs:
        parser.error('--record requires a full run')
    for name in args.programs:
        if name not in CASES:
            parser.error('unknown program ' + name)
    chosen = [p for p in CASES if not args.programs or p in args.programs]
    start = time.monotonic()
    head = [f'Run started {datetime.now(timezone.utc):%Y-%m-%d %H:%M} UTC',
            f'Python {python_version()} on {sys.platform}']
    lines, outputs = [], {}
    for program in chosen:
        t = time.monotonic()
        run = subprocess.run([sys.executable, '-IB', program], cwd=HERE, capture_output=True)
        if run.returncode or run.stderr or not run.stdout:
            sys.stderr.buffer.write(run.stdout + run.stderr)
            raise SystemExit(f'FAIL {program} (exit code {run.returncode})')
        output = run.stdout.decode('utf-8').replace('\r\n', '\n')
        path = SAVED / Path(program).with_suffix('.txt')
        if not args.record:
            if not path.is_file():
                raise SystemExit(f'Missing expected output {path.name}')
            expected = path.read_text(encoding='utf-8')
            if output != expected:
                sys.stderr.writelines(unified_diff(expected.splitlines(True), output.splitlines(True),
                                                   fromfile=path.name, tofile=program))
                raise SystemExit(f'FAIL {program} (output differs)')
        outputs[path] = output
        lines.append(f'PASS {program} ({time.monotonic()-t:.1f} s)')
        print(lines[-1], flush=True)
    summary = f'All {len(chosen)} checks passed in {time.monotonic()-start:.1f} s.'
    if args.record:
        SAVED.mkdir(exist_ok=True)
        for path, output in outputs.items():
            path.write_text(output, encoding='utf-8')
        (SAVED / 'run-record.txt').write_text('\n'.join(head + [''] + lines + [summary, '']), encoding='utf-8')
    print(summary)


if __name__ == '__main__':
    main()
