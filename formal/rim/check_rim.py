"""Rebuild the 66-pair reduction and its complete Lean dependencies."""
import argparse
from concurrent.futures import ThreadPoolExecutor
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
from track import check_track

RIM = ["RimTen", "RimTenGrid", "RimTenKernel", "EndExtra", "EndAngles", "NoFive", "SixtySix"]
QUERIES = ["Strip."+x for x in (
    "RimTen.sharp", "RimTen.edge", "RimTen.extra", "EndExtra.exactRow",
    "EndAngles.bound", "EndAngles.cost", "NoFive.cost", "NoFive.upper",
    "SixtySix.inventory", "SixtySix.top38", "SixtySix.original", "SixtySix.iff24",
    "SixtySix.compact", "SixtySix.periods"
)]


def inputs():
    paths, hashes, _ = check_track.inputs()
    require({p.stem for p in (HERE/"Strip").rglob("*.lean")} == set(RIM),
            "rim modules differ")
    for item in RIM:
        name = "Strip."+item
        file = name.replace(".", "/")+".lean"
        data = (HERE/file).read_bytes()
        text = data.decode("utf-8")
        require(name not in paths and not base.FORBIDDEN.search(text), name)
        ns = "Strip.RimTen" if item.startswith("RimTen") else name
        require(re.findall("^namespace (.*)$", text, re.M) == [ns], name)
        require(all(d in paths for d in re.findall("^import (.*)$", text, re.M)), name)
        paths[name] = file, data
        hashes["rim/"+file] = base.digest(data)
    hashes["rim/check_rim.py"] = base.digest(Path(__file__).read_bytes())
    need = {}

    def visit(name):
        if name in ("Lean", "Std") or name in need:
            return
        for parent in re.findall("^import (.*)$", paths[name][1].decode(), re.M):
            visit(parent)
        need[name] = paths[name]

    visit("Strip.SixtySix")
    require(all(("Strip."+n) in need for n in RIM), "unused module")
    return need, hashes


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--output", type=Path)
    opt = p.parse_args()
    paths, hashes = inputs()
    exe = shutil.which(opt.lean)
    require(exe, "Lean required")
    exe = os.path.abspath(exe)
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        env = dict(os.environ, LEAN_PATH=folder)
        env.pop("LEAN_SRC_PATH", None)
        (root/"Strip").mkdir()
        shutil.copyfile(HERE.parent/"lean-toolchain", root/"lean-toolchain")
        version = subprocess.check_output([exe, "--version"], cwd=root, env=env,
                                          timeout=60, text=True).strip()
        require("version "+base.VERSION+"," in version, version)

        def run(args):
            result = subprocess.run([exe, "-DwarningAsError=true", "-s", "131072", *args],
                                    cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, timeout=1800)
            require(result.returncode == 0 and "sorry" not in result.stdout,
                    args[-1]+"\n"+result.stdout[:3000])
            return result.stdout

        def build(name):
            file, src = paths[name]
            print("Building", name, flush=True)
            (root/file).write_bytes(src)
            obj = file[:-5]+".olean"
            run(["-o", obj, file])
            require((root/obj).is_file(), file)

        build("Strip.PropTrace")
        with ThreadPoolExecutor(1) as pool:
            job = pool.submit(build, "Strip.Truncate")
            for key in paths:
                if key in base.DEPENDENCIES and key != "Strip.PropTrace":
                    build(key)
            job.result()
        for key in paths:
            if key not in base.DEPENDENCIES and key != "Strip.Truncate":
                build(key)
        source = "import Strip.SixtySix\n"+"".join("#print axioms "+q+"\n" for q in QUERIES)
        (root/"Audit.lean").write_text(source)
        print("Auditing", len(QUERIES), "theorems", flush=True)
        out = run(["Audit.lean"])
        original = base.PUBLIC
        try:
            base.PUBLIC = QUERIES
            axioms = base.read_axioms(out)
        finally:
            base.PUBLIC = original
    require(inputs()[1] == hashes, "inputs changed")
    obj = dict(compiler=version, kernel="pass", axioms=axioms, sha256=hashes,
               modules=len(paths), audit_queries=len(QUERIES),
               scope="Top two counts excluded at each height, 66-pair reduction. "
                     "The remaining intervals and the sharp profile are undecided.")
    data = json.dumps(obj, indent=2, sort_keys=True)+"\n"
    if opt.output:
        with opt.output.open("x") as fp:
            fp.write(data)
    print(data, end="")


if __name__ == "__main__":
    main()
