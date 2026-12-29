"""Rebuild the corner estimates. Pass --ends to include the two-end argument."""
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
from rim import check_rim
from track import check_track

NAMES = ["TurnFee", "SixCorner", "SixCornerKernel", "SixCornerGrid", "RimFork",
         "NoSix", "PackOptimal", "FiftySeven"]
QUERIES = ["Strip."+x for x in (
    "TurnFee.sharpBound", "TurnFee.bound", "RimFork.both", "SixCorner.sharp",
    "SixCornerGrid.twentyFour", "NoSix.cost", "NoSix.upper", "NoSix.top",
    "PackOptimal.realize", "PackOptimal.optimal", "PackOptimal.inventory",
    "PackOptimal.necessary", "PackOptimal.iff15", "FiftySeven.inventory",
    "FiftySeven.top38", "FiftySeven.original", "FiftySeven.iff24", "FiftySeven.iff38",
    "FiftySeven.compact", "FiftySeven.small", "FiftySeven.periods"
)]


def inputs():
    paths, _, _ = check_track.inputs()
    rim, hashes = check_rim.inputs()
    paths.update(rim)
    require({p.stem for p in (HERE/"Strip").rglob("*.lean")} == set(NAMES)-{"PackOptimal"},
            "corner modules differ")
    for item in NAMES:
        name = "Strip."+item
        file = name.replace(".", "/")+".lean"
        src = "witness/PackOptimal.lean" if item == "PackOptimal" else "corner/"+file
        data = (HERE.parent/src).read_bytes()
        text = data.decode("utf-8")
        require(name not in paths and not base.FORBIDDEN.search(text), name)
        ns = "Strip.SixCorner" if item == "SixCornerKernel" else name
        require(re.findall("^namespace (.*)$", text, re.M) == [ns], name)
        require(all(d in paths for d in re.findall("^import (.*)$", text, re.M)), name)
        paths[name] = file, data
        hashes[src] = base.digest(data)
    hashes["corner/check_corner.py"] = base.digest(Path(__file__).read_bytes())
    need = {}

    def visit(name):
        if name in ("Lean", "Std") or name in need:
            return
        for parent in re.findall("^import (.*)$", paths[name][1].decode(), re.M):
            visit(parent)
        need[name] = paths[name]

    visit("Strip.FiftySeven")
    require(all(("Strip."+n) in need for n in NAMES), "unused module")
    return need, hashes


END_QUERIES = ["Strip."+x for x in (
    "RimFork.more", "SevenCorner.low", "SevenCorner.edge", "SevenCorner.align",
    "NoSeven.upper", "FortyThree.inventory", "FortyThree.top38", "FortyThree.original",
    "FortyThree.iff24", "FortyThree.compact", "FortyThree.periods",
)]


def extended(paths, hashes):
    """Read the optional second stage after its base dependencies are checked."""
    paths, hashes = paths.copy(), hashes.copy()
    extra = {"Strip.EndExtra": check_rim.inputs()[0]["Strip.EndExtra"]}
    folder = HERE.parent/"ends"/"Strip"
    for source in sorted(folder.rglob("*.lean")):
        name = "Strip."+source.stem
        data = source.read_bytes()
        text = data.decode("utf-8")
        require(name not in paths and name not in extra and
                not base.FORBIDDEN.search(text), name)
        extra[name] = "Strip/"+source.name, data
        hashes["ends/Strip/"+source.name] = base.digest(data)

    def visit(name, active):
        if name in ("Lean", "Std") or name in paths:
            return
        require(name in extra and name not in active, "missing or circular "+name)
        for dep in re.findall("^import (.*)$", extra[name][1].decode(), re.M):
            visit(dep, active | {name})
        paths[name] = extra[name]

    visit("Strip.FortyThree", set())
    require(set(extra) <= set(paths), "unused end module")
    return paths, hashes


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--output", type=Path)
    p.add_argument("--ends", action="store_true")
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
        def audit(module, queries):
            src = "import "+module+"\n"+"".join("#print axioms "+q+"\n" for q in queries)
            (root/"Audit.lean").write_text(src)
            print("Auditing", len(queries), "theorems", flush=True)
            out = run(["Audit.lean"])
            original = base.PUBLIC
            try:
                base.PUBLIC = queries
                return base.read_axioms(out)
            finally:
                base.PUBLIC = original

        axioms = audit("Strip.FiftySeven", QUERIES)
        scope = "Three top counts excluded at each height. 57-pair reduction."
        if opt.ends:
            old = set(paths)
            paths, hashes = extended(paths, hashes)
            for key in paths:
                if key not in old:
                    build(key)
            axioms.update(audit("Strip.FortyThree", END_QUERIES))
            scope = "Four top counts excluded at each height. 43-pair reduction."
    fresh = inputs()
    require((extended(*fresh) if opt.ends else fresh)[1] == hashes, "inputs changed")
    obj = dict(compiler=version, kernel="pass", axioms=axioms, sha256=hashes,
               modules=len(paths), audit_queries=len(axioms),
               scope=scope+" Two-colour 117-pair list conditional. Sharp profile undecided.")
    data = json.dumps(obj, indent=2, sort_keys=True)+"\n"
    if opt.output:
        with opt.output.open("x") as fp:
            fp.write(data)
    print(data, end="")


if __name__ == "__main__":
    main()
