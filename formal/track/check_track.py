"""Clean audit joining the contraction, two-colour reduction and endpoint counts."""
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
from extra import check_full

TRACK = ["VerticalEnds", "AngleLower", "RimFive", "NoFour", "Remaining", "TailGap"]
QUERIES = ["Strip."+x for x in (
    "VerticalEnds.countColumns", "VerticalEnds.count", "AngleLower.product",
    "AngleLower.lowerSurplus", "AngleLower.residual", "RimFive.five",
    "NoFour.tracks", "NoFour.cost", "NoFour.upper", "NoFour.fewer", "NoFour.last",
    "Remaining.inventory", "Remaining.iff38", "Remaining.compact", "Remaining.small",
    "Remaining.periods", "TailGap.add", "TailGap.transfer", "TailGap.divisible",
    "TailGap.bounded", "TailGap.classification",
)]


def inputs():
    ordinary, _ = base.snapshot()
    extra, hashes = check_full.inputs()
    paths = dict(ordinary)
    paths.update(extra)
    more = ["Strip.TwoSmall"]+["Strip."+name for name in TRACK]
    require({p.stem for p in (HERE/"Strip").rglob("*.lean")} == set(TRACK),
            "track modules differ")
    for name in more:
        file = name.replace(".", "/")+".lean"
        key = "witness/TwoSmall.lean" if name == more[0] else "track/"+file
        data = (HERE.parent/key).read_bytes()
        text = data.decode("utf-8")
        require(name not in paths and not base.FORBIDDEN.search(text), name)
        require(re.findall("^namespace (.*)$", text, re.M) == [name], name)
        require(all(d in paths for d in re.findall("^import (.*)$", text, re.M)), name)
        paths[name] = file, data
        hashes[key] = base.digest(data)
    hashes["track/check_track.py"] = base.digest(Path(__file__).read_bytes())
    return paths, hashes, more


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--output", type=Path)
    opt = p.parse_args()
    paths, hashes, more = inputs()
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
            for key in base.DEPENDENCIES:
                if key != "Strip.PropTrace":
                    build(key)
            job.result()
        for key in check_full.EXTRA[1:]+more:
            build(key)
        source = "import Strip.TailGap\n"+"".join("#print axioms "+q+"\n" for q in QUERIES)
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
               scope="Upper bound, 69-pair reduction and period transfer. "
                     "The remaining intervals and the sharp profile are undecided.")
    data = json.dumps(obj, indent=2, sort_keys=True)+"\n"
    if opt.output:
        with opt.output.open("x") as fp:
            fp.write(data)
    print(data, end="")


if __name__ == "__main__":
    main()
