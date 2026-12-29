"""Lean 4.22.0 negative controls for the first concrete three-row witness.

With --dry-run, inspect the two source mutations and their target goals only.
A full run requires a successful baseline and two specific false decisions.
Also verify a six-row counterexample on an actual grid in a full run.
No archived proof source or previous compilation product is modified.
"""
import argparse
from hashlib import sha256
import sys
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TIMEOUT = 600


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digits(v, base):
    """First cell in the least significant digit, as in ThreeRows.lean."""
    require(0 <= v < base**15, 'wrong packed width')
    return [v // (base**x) % base for x in range(15)]


def samples():
    """Cut at the namespace boundary and independently check the edits."""
    source = (ROOT / 'Strip' / 'Examples.lean').read_text(encoding='utf-8')
    mark = '\nend w15b2\n'
    require(source.count(mark) == 1, 'missing or repeated first witness')
    base = source.split(mark)[0] + mark + '\nend Strip.Examples\n'
    pins = [digits(int(v), 8) for v in re.findall(r'def p[012] : Pins 15 := pins (\d+)', base)]
    require(len(pins) == 3 and sum(v != 0 for row in pins for v in row) == 16, 'pin count')
    require(pins[0][:2] == [0, 1], 'expected one blank and one occupied cell')

    # The second entry in f0 is the actual release of the top row's second pin slot.
    start = base.index('def f0 ')
    block = base[start:base.index('] : List Picture', start)]
    entries = list(re.finditer(r'\((\d+), (\d+), (\d+)\)', block))
    require(len(entries) == 15, 'top release table')
    table = entries[1]
    picture = [digits(int(v), 4) for v in table.groups()]
    for y, row in enumerate(picture):
        for x, c in enumerate(row):
            if y in (0, 2) or x in (0, 14):
                require(c != 1, 'original frame')
            require((not x or c != row[x-1]) and (not y or c != picture[y-1][x]), 'original edge')
            if pins[y][x]:
                require((pins[y][x] != c+1) == ((y, x) == (0, 1)), 'original release')
    # Replace just (0,0) by Lean colour 1, the frame colour, leaving the pin word intact.
    lo, hi = table.span(1)
    wrong = int(table.group(1)) - picture[0][0] + 1
    require(digits(wrong, 4) == [1]+picture[0][1:], 'mutation affected another column')
    bad_fill = base[:start+lo] + str(wrong) + base[start+hi:]

    claim = 'theorem realized : attained 15 2 3 16 := by'
    require(base.count(claim) == 1, 'missing original claim')
    bad_count = base.replace(claim, claim.replace(' 16 ', ' 17 '))
    first = base[:base.index(claim)].count('\n') + 1
    lines = base.splitlines()
    check = '  · decide +kernel'
    goals = [check, check, '  · exact impossible', check, check, check]
    require(lines[first].startswith('  apply witness p0 p1 p2 ') and
            lines[first+1:first+7] == goals, 'witness goal order')
    for edit in (bad_fill, bad_count):
        require(sum(a != b for a, b in zip(lines, edit.splitlines(), strict=True)) == 1,
                'expected a single changed line')
    return base, [('BadFill', bad_fill, first+5), ('BadCount', bad_count, first+2)]


def rejected(proc, filename, line):
    """A toolchain, parser, timeout or unrelated type error cannot pass."""
    text = proc.stdout
    errors = re.findall(r'(?m)^(.+?\.lean):(\d+):\d+: error(?:\([^)]*\))?:', text)
    return (proc.returncode == 1 and errors == [(filename, str(line))] and
            bool(re.search(r'\bdecide\b.*\b(?:false|isFalse)\b', text, re.I | re.S)) and
            not re.search(r'timeout|heartbeats|recursion depth|out of memory|panic|exception',
                          text, re.I))


def seam_example(exe, work, env):
    """Check a real counterexample to dropping the seam-release information.

    Grid and ThreeRows were just rebuilt. Reuse those two fresh objects and
    build the remaining dependencies using the main checker's import order.
    Keep the example outside the upper-bound proof and audit it separately.
    """
    sys.path.insert(0, str(ROOT))
    from check import DEPENDENCIES, FORBIDDEN, STANDARD, screen

    completed = {"Std", "Lean", "Strip.Grid", "Strip.ThreeRows"}

    def compile_file(name, source):
        """Require a successful warning-free build from the supplied bytes."""
        path = name.replace(".", "/")
        (work / (path+".lean")).write_text(source, encoding="utf-8")
        proc = subprocess.run([exe, "-s", "65536", "-DwarningAsError=true",
                               "-o", path+".olean", path+".lean"], cwd=work, env=env,
                              timeout=TIMEOUT, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        if proc.returncode or "sorry" in proc.stdout or not (work/(path+".olean")).is_file():
            raise ValueError(name+" build failed\n"+proc.stdout[:3000])
        return proc.stdout

    def need(name):
        """Follow the allowlisted graph without reading any input build products."""
        if name in completed:
            return
        for dep in DEPENDENCIES[name]:
            need(dep)
        src = (ROOT / (name.replace(".", "/")+".lean")).read_text(encoding="utf-8")
        screen(name, src)
        compile_file(name, src)
        completed.add(name)

    imports = ["Strip.Exchange", "Strip.Fixed"]
    for name in imports:
        need(name)
    example = Path(__file__).with_name("SeamFailure.lean").read_bytes()
    source = example.decode("utf-8")
    require(not FORBIDDEN.search(source), "forbidden construct in example")
    require(re.findall(r"(?m)^import (.*)$", source) == imports, "example imports")
    require("#print" not in source, "unexpected example queries")
    names = ["Strip.SeamFailure."+s for s in ("minimal", "same", "failure", "counterexample")]
    out = compile_file("Strip.SeamFailure", source+"\n"+"".join("#print axioms "+s+"\n" for s in names))
    for name in names:
        key = re.escape("'"+name+"'")
        found = re.search(key+r" depends on axioms:\s*\[([^\]]*)\]", out)
        if found:
            deps = {s.strip() for s in found.group(1).split(",") if s.strip()}
        else:
            require(re.search(key+r" does not depend on any axioms", out), name+" missing")
            deps = set()
        require(deps <= STANDARD, name+" has nonstandard dependencies")
        print(name, sorted(deps), flush=True)
    print("SeamFailure.lean verified", sha256(example).hexdigest(), flush=True)


def run(compiler, baseline, edits):
    exe = shutil.which(compiler)
    require(exe, 'Lean 4.22.0 is required')
    exe = os.path.abspath(exe)
    env = dict(os.environ)
    env.pop('LEAN_SRC_PATH', None)
    with tempfile.TemporaryDirectory(prefix='strip-controls-') as tmp:
        work = Path(tmp).resolve()
        (work / 'Strip').mkdir()
        shutil.copyfile(ROOT / 'lean-toolchain', work / 'lean-toolchain')
        env['LEAN_PATH'] = str(work)
        version = subprocess.check_output([exe, '--version'], cwd=work, env=env,
                                          text=True, timeout=TIMEOUT).strip()
        require(re.search(r'\bversion 4\.22\.0(?=[,\s)]|$)', version), 'unexpected '+version)
        print(version, flush=True)
        jobs = [(name, (ROOT / 'Strip' / (name+'.lean')).read_text(encoding='utf-8'), None)
                for name in ('Grid', 'ThreeRows')]
        for name, source, expected in jobs + [('Baseline', baseline, None)] + edits:
            filename = f'Strip/{name}.lean'
            output = f'Strip/{name}.olean'
            (work / filename).write_text(source, encoding='utf-8')
            proc = subprocess.run([exe, '-DwarningAsError=true', '-o', output, filename],
                                  cwd=work, env=env, timeout=TIMEOUT, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if expected is None:
                ok = proc.returncode == 0 and (work / output).is_file() and 'sorry' not in proc.stdout
            else:
                ok = rejected(proc, filename, expected)
            if not ok:
                print(proc.stdout, flush=True)
                raise ValueError(f'{filename}: inconclusive, expected rejection line {expected}')
            status = 'compiled' if expected is None else f'false decision rejected on line {expected}'
            print(filename, status, flush=True)
        seam_example(exe, work, env)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument('--lean', default='lean')
    group.add_argument('--dry-run', action='store_true')
    args = cli.parse_args()
    original, changes = samples()
    if args.dry_run:
        print('Source edits checked only. Lean not run.')
        for stem, _, line in changes:
            print(stem, 'target line', line)
    else:
        run(args.lean, original, changes)
