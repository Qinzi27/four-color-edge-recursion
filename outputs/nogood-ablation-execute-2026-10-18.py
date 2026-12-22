"""Execute one operational stage and preserve exclusive logs and real timings.

This wrapper only launches frozen entrypoints. It is outside the mathematical
source freeze; its metadata records arguments and process-local TEMP/TMP use.
It changes no machine configuration and refuses to overwrite any result.
"""

from argparse import ArgumentParser
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import time


def main():
    """Run a stage with UTF-8 and keep even a failed subprocess's entire log."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('stage', choices=('prepare', 'run', 'check', 'unittest', 'validation'))
    parser.add_argument('--suffix', default='2026-10-18')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    stamp = args.suffix
    manifest = f'outputs/quaternary-nogood-ablation-manifest-{stamp}.json.gz'
    report = f'outputs/quaternary-nogood-ablation-{stamp}.json.gz'
    runner = 'scripts/validate_quaternary_nogood_ablation.py'
    commands = {
        'prepare': [runner, 'prepare', '--manifest', manifest],
        'run': [runner, 'run', '--manifest', manifest, '--output', report],
        'check': [runner, 'check', '--manifest', manifest, '--report', report,
                  '--output', f'outputs/quaternary-nogood-ablation-check-{stamp}.json'],
        'unittest': ['-m', 'unittest', 'discover', '-s', 'tests', '-v'],
        'validation': ['scripts/validate.py', '--output', f'outputs/validation-nogood-ablation-{stamp}.json'],
    }
    log = root / f'outputs/nogood-ablation-{args.stage}-{stamp}.txt'
    metadata = root / f'outputs/nogood-ablation-{args.stage}-execution-{stamp}.json'
    if log.exists() or metadata.exists():
        raise FileExistsError('choose a new unique suffix; existing evidence is retained')
    if args.stage == 'validation' and (root / commands['validation'][-1]).exists():
        raise FileExistsError('validation result exists')
    environment = dict(os.environ)
    environment['PYTHONIOENCODING'] = 'utf-8'
    if args.stage in ('unittest', 'validation'):
        temporary = root / f'outputs/.tmp-nogood-ablation-{stamp}'
        temporary.mkdir(exist_ok=True)
        environment['TEMP'] = environment['TMP'] = str(temporary)
    command = [sys.executable, '-X', 'utf8', *commands[args.stage]]
    started_utc, started = datetime.now(timezone.utc).isoformat(), time.perf_counter()
    with log.open('x', encoding='utf-8') as handle:
        process = subprocess.Popen(command, cwd=root, env=environment, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, text=True, encoding='utf-8')
        for line in process.stdout:
            handle.write(line)
            handle.flush()
            if args.stage in ('prepare', 'run', 'check'):
                print(line, end='', flush=True)
        code = process.wait()
    value = {'stage': args.stage, 'command_arguments': commands[args.stage],
             'started_at_utc': started_utc, 'completed_at_utc': datetime.now(timezone.utc).isoformat(),
             'command_wall_seconds': time.perf_counter() - started, 'exit_code': code,
             'log': log.relative_to(root).as_posix(),
             'process_local_temporary_directory': args.stage in ('unittest', 'validation')}
    with metadata.open('x', encoding='utf-8') as handle:
        json.dump(value, handle, ensure_ascii=False, indent=2)
        handle.write('\n')
    print(json.dumps(value, ensure_ascii=False), flush=True)
    if args.stage in ('unittest', 'validation') or code:
        print('\n'.join(log.read_text(encoding='utf-8').splitlines()[-35:]), flush=True)
    return code


if __name__ == '__main__':
    raise SystemExit(main())
