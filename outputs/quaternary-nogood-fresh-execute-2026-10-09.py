"""Run one declared operational stage with exclusive logs and elapsed metadata.

This helper does not define mathematical inputs or algorithms and is outside
the 350-source freeze. TEMP/TMP changes affect only its child process. Each
stage refuses to overwrite its prior log, result or execution metadata.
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
    """Launch the existing entrypoints and preserve output even on failure."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "unittest", "validation", "run", "check"))
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    stem = "quaternary-nogood-fresh"
    date = "2026-10-09"
    manifest = f"outputs/{stem}-manifest-{date}.json.gz"
    report = f"outputs/{stem}-{date}.json.gz"
    checker = f"outputs/{stem}-check-{date}.json"
    runner = "scripts/validate_quaternary_nogood_fresh.py"
    commands = {
        "prepare": [runner, "prepare", "--manifest", manifest],
        "unittest": ["-m", "unittest", "discover", "-s", "tests", "-v"],
        "validation": ["scripts/validate.py", "--output", f"outputs/validation-nogood-fresh-{date}.json"],
        "run": [runner, "run", "--manifest", manifest, "--output", report],
        "check": [runner, "check", "--manifest", manifest, "--report", report, "--output", checker],
    }
    log = root / f"outputs/nogood-fresh-{args.stage}-{date}.txt"
    metadata = root / f"outputs/nogood-fresh-{args.stage}-execution-{date}.json"
    if log.exists() or metadata.exists():
        raise FileExistsError("choose a distinct run artifact; existing evidence is preserved")
    if args.stage == "validation" and (root / commands["validation"][-1]).exists():
        raise FileExistsError("validation report already exists")
    environment = dict(os.environ)
    environment["PYTHONIOENCODING"] = "utf-8"
    if args.stage in ("unittest", "validation"):
        temporary = root / f"outputs/.tmp-nogood-fresh-{date}"
        temporary.mkdir(exist_ok=True)
        environment["TEMP"] = environment["TMP"] = str(temporary)
    started_utc = datetime.now(timezone.utc).isoformat()
    started = time.perf_counter()
    command = [sys.executable, "-X", "utf8", *commands[args.stage]]
    with log.open("x", encoding="utf-8") as saved:
        process = subprocess.Popen(command, cwd=root, env=environment, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, text=True, encoding="utf-8")
        for line in process.stdout:
            saved.write(line)
            saved.flush()
            if args.stage in ("prepare", "run"):
                print(line, end="", flush=True)
        code = process.wait()
    elapsed = time.perf_counter() - started
    data = {"stage": args.stage, "started_at_utc": started_utc,
            "completed_at_utc": datetime.now(timezone.utc).isoformat(),
            "command_arguments": commands[args.stage], "command_wall_seconds": elapsed,
            "exit_code": code, "log": log.relative_to(root).as_posix(),
            "process_local_temporary_directory": args.stage in ("unittest", "validation")}
    with metadata.open("x", encoding="utf-8") as saved:
        json.dump(data, saved, ensure_ascii=False, indent=2)
        saved.write("\n")
    print(json.dumps(data, ensure_ascii=False), flush=True)
    if args.stage in ("unittest", "validation"):
        print("\n".join(log.read_text(encoding="utf-8").splitlines()[-9:]), flush=True)
    if code:
        print("\n".join(log.read_text(encoding="utf-8").splitlines()[-35:]), flush=True)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
