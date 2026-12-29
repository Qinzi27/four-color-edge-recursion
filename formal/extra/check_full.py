"""Check the full two-row contraction from a clean temporary directory.

The main conclusions depend transitively on the width-18 SAT proof.
A separate example tests the ordinary deletion rule.
Allow substantial memory and time in addition to the ordinary build.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import check as base
from check import require

NAMES = ["Truncate", "ShortWord", "ShortPhysical", "ShortChain", "ShortTransfer",
         "ShortRows", "ShortWalk", "ShortRelease", "ShortOutside", "ShortExample", "ShortConclusion",
         "EndTen", "EndTenGrid", "EndTenBudget", "TwentyFour", "ModSeventeen", "FinalAnchor"]
EXTRA = ["Strip." + name for name in NAMES]
# Audit final statements and the most delicate intermediate steps.
# Keeping the number of repeated traversals of the large SAT term
# small also reduces peak work on the machine checking this proof.
QUERIES = [
    "Strip.ShortExample.valid", "Strip.ShortExample.ordinary", "Strip.ShortExample.reordered",
    "Strip.ShortChain.forbidden", "Strip.ShortConclusion.original", "Strip.ShortConclusion.sparse",
    "Strip.EndTen.sharp", "Strip.EndTenBudget.trim", "Strip.TwentyFour.narrow",
    "Strip.ModSeventeen.certificate", "Strip.ModSeventeen.lengthBound", "Strip.ModSeventeen.narrow",
    "Strip.FinalAnchor.inventory", "Strip.FinalAnchor.shrink", "Strip.FinalAnchor.stable",
    "Strip.FinalAnchor.compact", "Strip.FinalAnchor.iff38", "Strip.FinalAnchor.reduction",
    "Strip.FinalAnchor.periods",
]


def inputs():
    ordinary, report = base.snapshot()
    deps = dict(base.DEPENDENCIES)
    sources = dict(ordinary)
    hashes = report["sha256"].copy()
    actual = {p.stem for p in (HERE/"Strip").rglob("*.lean")}
    require(actual == set(NAMES), "wrong extra source inventory")
    for name in EXTRA:
        path = name.replace(".", "/") + ".lean"
        raw = (HERE/path).read_bytes()
        text = raw.decode("utf-8")
        require(not base.FORBIDDEN.search(text), name)
        imports = re.findall(r"^import (.*)$", text, re.M)
        require(all(x in deps or x == "Std" for x in imports), name)
        require(re.findall(r"^namespace (.*)$", text, re.M) == [name], name)
        sources[name] = path, raw
        deps[name] = imports
        hashes["extra/"+path] = base.digest(raw)
    hashes["extra/check_full.py"] = base.digest(Path(__file__).read_bytes())
    frozen = {}

    def visit(name):
        if name in ("Lean", "Std") or name in frozen:
            return
        for previous in deps[name]:
            visit(previous)
        frozen[name] = sources[name]
    visit("Strip.ShortExample")
    visit(EXTRA[-1])
    require(set(EXTRA) <= set(frozen), "missing contraction dependency")
    return frozen, hashes


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--output", type=Path)
    opt = p.parse_args()
    paths, hashes = inputs()
    queries = QUERIES
    compiler = shutil.which(opt.lean)
    require(compiler, "Lean required")
    compiler = os.path.abspath(compiler)
    env = dict(os.environ)
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_PATH", None)
    version = subprocess.check_output([compiler, "--version"], env=env,
                                      cwd=HERE.parent, text=True).strip()
    require("version "+base.VERSION+"," in version, version)
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        env["LEAN_PATH"] = str(root)
        (root/"Strip").mkdir()
        shutil.copyfile(HERE.parent/"lean-toolchain", root/"lean-toolchain")

        def build(name):
            file, src = paths[name]
            print("Building", name, flush=True)
            (root/file).write_bytes(src)
            obj = file[:-5]+".olean"
            res = subprocess.run([compiler, "-DwarningAsError=true", "-s", "131072",
                                  "-o", obj, file], cwd=root, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 timeout=1800)
            require(res.returncode == 0 and "sorry" not in res.stdout and
                    (root/obj).is_file(), name + "\n" + res.stdout[:2000])

        build("Strip.PropTrace")
        with ThreadPoolExecutor(1) as pool:
            job = pool.submit(build, "Strip.Truncate")
            for key in paths:
                if key not in EXTRA and key != "Strip.PropTrace":
                    build(key)
            job.result()
        for key in EXTRA[1:]:
            build(key)
        source = "import Strip.ShortExample\nimport Strip.FinalAnchor\n" + "".join("#print axioms "+q+"\n" for q in queries)
        (root/"Audit.lean").write_text(source)
        out = subprocess.check_output([compiler, "-DwarningAsError=true", "Audit.lean"],
                                      text=True, cwd=root, env=env, timeout=1200)
        require("sorry" not in out, "placeholder found")
        original = base.PUBLIC
        try:
            base.PUBLIC = queries
            axioms = base.read_axioms(out)
        finally:
            base.PUBLIC = original
    require(inputs()[1] == hashes, "inputs changed")
    obj = dict(compiler=version, kernel="pass", axioms=axioms, sha256=hashes,
               modules=len(paths), audit_queries=len(queries),
               scope="Contraction and stability, with an equivalence to finite upper "
                     "tests. No evaluation of those tests.")
    data = json.dumps(obj, indent=2, sort_keys=True)+"\n"
    if opt.output:
        with opt.output.open("x") as fp:
            fp.write(data)
    print(data, end="")


if __name__ == "__main__":
    main()
