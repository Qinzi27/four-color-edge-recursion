"""Local, memory-intensive width-18 colour-word shortening certificate.

Run from the repository using python3 -B formal/extra/check_word.py.
This is deliberately separate from the ordinary 136-module CI target.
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

EXTRA = {
    "Strip.Truncate": ["Strip.PropTrace"],
    "Strip.ShortWord": ["Strip.Truncate"],
    "Strip.ShortPhysical": ["Strip.ShortWord", "Strip.ColourRun"],
}


def inputs():
    ordinary, _ = base.snapshot()
    dep = dict(base.DEPENDENCIES, **EXTRA)
    frozen = {}
    names = []

    def visit(name):
        if name in ("Lean", "Std") or name in frozen:
            return
        for previous in dep[name]:
            visit(previous)
        if name in EXTRA:
            path = name.replace(".", "/") + ".lean"
            raw = (HERE/path).read_bytes()
            text = raw.decode("utf-8")
            require(not base.FORBIDDEN.search(text), name)
            require(re.findall(r"^import (.*)$", text, re.M) == dep[name], name)
            require(re.findall(r"^namespace (.*)$", text, re.M) == [name], name)
            names.extend(name+"."+x for x in re.findall(r"^theorem (\w+)", text, re.M))
            frozen[name] = path, raw
        else:
            frozen[name] = ordinary[name]
    for key in EXTRA:
        visit(key)
    require(len(names) == len(set(names)) == 13, "wrong public theorem inventory")
    return frozen, names


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--output", type=Path)
    opt = p.parse_args()
    paths, queries = inputs()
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
        build("Strip.ShortWord")
        build("Strip.ShortPhysical")
        source = "import Strip.ShortPhysical\n" + "".join("#print axioms "+q+"\n" for q in queries)
        (root/"Audit.lean").write_text(source)
        out = subprocess.check_output([compiler, "-DwarningAsError=true", "Audit.lean"],
                                      text=True, cwd=root, env=env, timeout=180)
        require("sorry" not in out, "placeholder found")
        base.PUBLIC = queries
        axioms = base.read_axioms(out)
    # The source screen also verifies the ordinary target's original query list.
    require(all((HERE if key in EXTRA else HERE.parent).joinpath(filename).read_bytes() == src
                for key, (filename, src) in paths.items()), "inputs changed")
    hashes = {("extra/" if k in EXTRA else "")+f: base.digest(raw)
              for k, (f, raw) in paths.items()}
    hashes["extra/check_word.py"] = base.digest(Path(__file__).read_bytes())
    obj = dict(compiler=version, kernel="pass", axioms=axioms, sha256=hashes,
               scope="Selectable cuts on the four inner groups of the physical colour word. "
                     "No conclusion about minimality of the shortened board.")
    data = json.dumps(obj, indent=2, sort_keys=True)+"\n"
    if opt.output:
        with opt.output.open("x") as fp:
            fp.write(data)
    print(data, end="")


if __name__ == "__main__":
    main()
