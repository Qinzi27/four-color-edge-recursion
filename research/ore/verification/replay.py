"""Run all checks on private temporary copies, then compare frozen results."""
from pathlib import Path
from shutil import copyfile
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory
import json

HERE = Path(__file__).resolve().parent
EXPECTED = HERE.parents[2] / 'outputs' / 'ore'


def replay():
    """Keep frozen inputs and receipts read-only. The underlying tests fail closed."""
    with TemporaryDirectory(prefix="ore-check-") as tmp:
        directory = Path(tmp)
        for name in ('PLAN.md', 'census.py', 'crosscheck.py', 'deficits.py',
                     'four.py', 'deficits.plan.json', 'four.plan.json'):
            copyfile(HERE/name, directory/name)
        commands = [
            ('crosscheck.json', ['crosscheck.py', '--out', 'crosscheck.json']),
            ('census.json', ['census.py', '--crosscheck', 'crosscheck.json',
                             '--out', 'census.json']),
            ('deficits.result.json', ['deficits.py', 'run']),
            ('four.json', ['four.py', 'run']),
        ]
        for name, args in commands:
            result = run([executable, *args], cwd=directory, check=True, stdout=-1)
            if name == 'deficits.result.json':
                observed = json.loads(result.stdout)
            else:
                observed = json.loads((directory/name).read_bytes())
            if observed != json.loads((EXPECTED/name).read_bytes()):
                raise ValueError(f"Different results in {name}")
            if name == 'crosscheck.json':
                # census.py hashes the independent report byte for byte.
                # Convert only this new temporary output to the archived LF
                # encoding. Preserve the frozen inputs and all original checks.
                report = directory / name
                canonical = report.read_bytes().replace(b'\r\n', b'\n')
                if canonical != (EXPECTED / name).read_bytes():
                    raise ValueError("Unexpected crosscheck report bytes")
                report.write_bytes(canonical)
            print("Reproduced", name, flush=True)


if __name__ == '__main__':
    replay()
