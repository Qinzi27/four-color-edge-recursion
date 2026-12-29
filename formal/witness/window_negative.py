"""Exercise the window tactic on one valid and eight invalid inputs.

Run from the project root with the same compiler as formal/check.py.
All proof fragments are generated in an empty temporary directory.
We check the diagnostic category as well as nonzero exit status. The
three weakened window conclusions give local models, not global boards.
"""

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import check

# One small proof of True and five separate attempts to derive False.
# The sign mutation changes the search metadata but keeps the theorem.
# It must get as far as a type error from the kernel.
HELPERS = r"""import Strip.PropTrace
namespace Strip.TraceControls
open Lean Meta Elab Tactic PropTrace

syntax (name := manualProof) "manualProof " num : tactic
@[tactic manualProof] def mkManual : Tactic := fun syn => withMainContext do
  let g ← getMainGoal
  let p ← g.getType
  let pf ← withLocalDeclD `opposite (mkNot p) fun h => do
    let db ← prepare p h
    let control := syn[1].isNatLit?.get!
    let test := if control == 2 then
                  let altered := {db.clauses[2]! with lits := #[(1 : Int)]}
                  {db with clauses := db.clauses.set! 2 altered}
                else db
    let trace := if control == 3 then "3 0 3 0\n"
                 else if control == 4 then "4 0 1 2 0\n"
                 else if control == 5 then "3 1 0 1 2 0\n"
                 else "3 0 1 2 0\n"
    let proof ← reconstruct test trace
    mkLambdaFVars #[h] proof
  g.assign (mkApp2 (mkConst ``Classical.byContradiction) p pf)
  replaceMainGoal []
end Strip.TraceControls
"""
ERRORS = [None, "no contradiction at end of hints", "(kernel) application type mismatch",
          "invalid predecessor 3 for 3", "nonsequential trace 4 3", "no empty clause"]


def variants():
    """Remove either of two possible conclusions or the rigidity input."""
    source = (ROOT / 'Strip' / 'Sieve.lean').read_text(encoding='utf8')
    changes = [('Five', 'runN b y ∨ ', ''),
               ('Side', 'side y b ∨ ', ''),
               ('Odd', 'middle b y w →', 'line b → line y → line w → stack b y → '
                'stack y w → top b → bot w → cross b y → cross w y → backed b y w →')]
    for name, pattern, new in changes:
        if source.count(pattern) != 1:
            raise ValueError('Unexpected theorem form')
        yield name, source.replace(pattern, new)


def verify(compiler, tmp):
    """Compile only prerequisites. Never trust a stale object file."""
    exe = shutil.which(compiler)
    if not exe:
        raise RuntimeError('Lean 4.22.0 required')
    exe = os.path.abspath(exe)
    sources, before = check.snapshot()
    env = dict(os.environ, LEAN_PATH=str(tmp))
    env.pop('LEAN_SRC_PATH', None)
    shutil.copyfile(ROOT / 'lean-toolchain', tmp / 'lean-toolchain')
    version = subprocess.check_output([exe, '--version'], cwd=tmp, env=env, text=True)
    check.require(re.search(r'\bversion 4\.22\.0(?=[,\s)]|$)', version), version)
    (tmp / 'Strip').mkdir()

    def attempt(name, src, expected=None):
        """Enforce one specific rejection, or a clean positive build."""
        path = name.replace('.', '/') + '.lean'
        (tmp/path).write_text(src, encoding='utf8')
        obj = path[:-5] + '.olean'
        proc = subprocess.run([exe, '-DwarningAsError=true', '-s', '65536',
                               '-o', obj, path], cwd=tmp, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              timeout=180)
        if expected is None:
            valid = proc.returncode == 0 and (tmp/obj).is_file() and 'sorry' not in proc.stdout
        else:
            valid = (proc.returncode == 1 and proc.stdout.count('error:') == 1 and
                     'error: ' + expected in proc.stdout and
                     not re.search(r'panic|timeout|out of memory|heartbeats',proc.stdout,re.I))
        check.require(valid, name + ' inconclusive ' + proc.stdout[:1000])
        if name.startswith(('Trial','Drop')):
            print(name, expected or 'accepted', flush=True)

    built = set()
    def build(name):
        """Visit the source manifest in dependency order."""
        if name in built or name in ('Std','Lean'):
            return
        for dep in check.DEPENDENCIES[name]:
            build(dep)
        attempt(name, sources[name][1].decode('utf8'))
        built.add(name)

    build('Strip.PropTrace')
    attempt('CertChecks', HELPERS)
    for i, message in enumerate(ERRORS):
        goal = 'True' if i == 0 else 'False'
        src = f'import CertChecks\ntheorem test : {goal} := by manualProof {i}\n'
        attempt(f'Trial{i}', src, message)
    build('Strip.LowCost')
    for name, src in variants():
        attempt('Drop'+name, src, 'no refutation: 10 s SATISFIABLE')
    check.require(before == check.snapshot()[1], 'source changed during tests')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--lean', default='lean')
    with tempfile.TemporaryDirectory(prefix='window-negative-') as work:
        verify(cli.parse_args().lean, Path(work).resolve())
