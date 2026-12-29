"""Fresh build and axiom audit for the conditional two-colour reduction."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import check as base
from check import require


def inputs():
    """Freeze only the dependencies used by the conditional result."""
    modules, _ = base.snapshot()
    data = (HERE/"TwoSmall.lean").read_bytes()
    text = data.decode("utf-8")
    require(not base.FORBIDDEN.search(text), "forbidden construct")
    require(re.findall("^import (.*)$", text, re.M) ==
            ["Strip.AnchorMove", "Strip.Pump"], "unexpected imports")
    names = ["Strip.TwoSmall."+n for n in re.findall(r"^theorem (\w+)", text, re.M)]
    require(len(set(names)) == len(names) == 10, "wrong declaration inventory")
    frozen = {}

    def visit(name):
        if name in ("Std", "Lean") or name in frozen:
            return
        for previous in base.DEPENDENCIES[name]:
            visit(previous)
        path, blob = modules[name]
        frozen[path] = blob

    visit("Strip.AnchorMove")
    visit("Strip.Pump")
    frozen["witness/TwoSmall.lean"] = data
    hashes = {name: base.digest(blob) for name, blob in frozen.items()}
    hashes["witness/two_small.py"] = base.digest(Path(__file__).read_bytes())
    hashes["check.py"] = base.digest((HERE.parent/"check.py").read_bytes())
    return frozen, hashes, names


def main():
    """Check all statements with the pinned compiler and no ambient Lean path."""
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--output", type=Path)
    opt = p.parse_args()
    compiler = shutil.which(opt.lean)
    require(compiler, "Lean required")
    compiler = os.path.abspath(compiler)
    files, hashes, names = inputs()
    with tempfile.TemporaryDirectory() as wd:
        root = Path(wd)
        shutil.copyfile(HERE.parent/"lean-toolchain", root/"lean-toolchain")
        (root/"Strip").mkdir()
        env = dict(os.environ, LEAN_PATH=str(root))
        env.pop("LEAN_SRC_PATH", None)
        version = subprocess.check_output([compiler, "--version"], cwd=root, env=env,
                                          text=True, timeout=60).strip()
        require("version "+base.VERSION+"," in version, version)
        for key, src in files.items():
            file = key.replace("witness/", "Strip/")
            print("Building", file, flush=True)
            (root/file).write_bytes(src)
            obj = file[:-5]+".olean"
            res = subprocess.run([compiler, "-DwarningAsError=true", "-s", "65536",
                                  "-o", obj, file], text=True, cwd=root, env=env,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 timeout=600)
            require(res.returncode == 0 and "sorry" not in res.stdout and
                    (root/obj).is_file(), file+"\n"+res.stdout[:2000])
        query = "import Strip.TwoSmall\n"+"".join("#print axioms "+n+"\n" for n in names)
        (root/"Audit.lean").write_text(query)
        result = subprocess.check_output([compiler, "-DwarningAsError=true", "Audit.lean"],
                                         text=True, cwd=root, env=env, timeout=600)
        public = base.PUBLIC
        try:
            base.PUBLIC = names
            axioms = base.read_axioms(result)
        finally:
            base.PUBLIC = public
    require(inputs()[1] == hashes, "inputs changed")
    report = dict(compiler=version, axioms=axioms, sha256=hashes, kernel="pass",
                  modules=len(files), audit_queries=len(names),
                  scope="Conditional on Reclose and Pack. The fifteen tests are unevaluated.")
    data = json.dumps(report, indent=2, sort_keys=True)+"\n"
    if opt.output:
        with opt.output.open("x") as out:
            out.write(data)
    print(data, end="")


if __name__ == "__main__":
    main()
