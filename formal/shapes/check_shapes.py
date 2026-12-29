"""Check the end reductions and the 20-count and 19-count criteria at width 18."""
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
from corner import check_corner

NAMES = ["CapEndCost", "CapRectangle", "HeavyCut", "SixCuts",
         "EndPatterns", "LocalNine", "EndShapeTests"]
MIDDLE = ["FreeRows", "QuietRows", "MiddleCharge", "LightRows", "LastStrip",
          "SharpMiddle", "LongQuiet", "LongLight", "LongCharge", "LongStrip",
          "TwentyChecks", "Nineteen"]
NAMES += MIDDLE
QUERIES = ["Strip."+name for name in (
    "CapEndCost.floorCap", "CapEndCost.totalCap", "CapRectangle.exclude",
    "HeavyCut.force", "HeavyCut.Shape.half", "HeavyCut.Half.masks",
    "SixCuts.closeA", "SixCuts.intersects", "EndPatterns.alternatives",
    "EndShapeTests.pattern", "EndShapeTests.equivalent", "EndShapeTests.inventory",
    "EndShapeTests.split", "EndShapeTests.compact", "EndShapeTests.periods",
)]


def inputs():
    return check_corner.extended(*check_corner.inputs())


def extend(paths, hashes):
    modules = paths.copy()
    digests = hashes.copy()
    require({p.stem for p in (HERE/"Strip").rglob("*.lean")} == set(NAMES),
            "shape module list")
    queries = QUERIES.copy()
    for label in NAMES:
        name = "Strip."+label
        file = "Strip/"+label+".lean"
        data = (HERE/file).read_bytes()
        text = data.decode("utf8")
        require(name not in modules and not base.FORBIDDEN.search(text), label)
        require(re.findall("^namespace (.*)$", text, re.M) == [name], label)
        require(all(d in modules for d in re.findall("^import (.*)$", text, re.M)), label)
        if label == "LocalNine" or label in MIDDLE:
            names = re.findall(r"^theorem ([\w.']+)", text, re.M)
            require(names, "no local charge theorem")
            queries.extend(name+"."+x for x in names)
        modules[name] = file, data
        digests["shapes/"+file] = base.digest(data)
    digests["shapes/check_shapes.py"] = base.digest(Path(__file__).read_bytes())
    return modules, digests, queries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    paths, hashes = inputs()
    exe = shutil.which(args.lean)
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

        def run(*args):
            result = subprocess.run([exe, "-DwarningAsError=true", "-s", "131072", *args],
                                    cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, timeout=1800)
            require(result.returncode == 0 and "sorry" not in result.stdout,
                    args[-1]+"\n"+result.stdout[:3000])
            return result.stdout

        def build(name):
            file, data = paths[name]
            print("Building", name, flush=True)
            (root/file).write_bytes(data)
            obj = file[:-5]+".olean"
            run("-o", obj, file)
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

        paths, hashes, queries = extend(paths, hashes)
        for label in NAMES:
            build("Strip."+label)
        src = "".join("import Strip."+x+"\n" for x in NAMES)
        src += "".join("#print axioms "+q+"\n" for q in queries)
        (root/"Audit.lean").write_text(src)
        print("Auditing", len(queries), "theorems", flush=True)
        output = run("Audit.lean")
        original = base.PUBLIC
        try:
            base.PUBLIC = queries
            axioms = base.read_axioms(output)
        finally:
            base.PUBLIC = original
    require(extend(*inputs())[1] == hashes, "inputs changed")
    report = dict(compiler=version, kernel="pass", modules=len(paths),
                  axioms=axioms, sha256=hashes, audit_queries=len(queries),
                  scope="Odd-height three-colour recurrence from 81. Twenty counts for the "
                        "formula, nineteen sufficient for the gap given two-colour bounds. "
                        "The finite geometric and colour searches remain external.")
    data = json.dumps(report, indent=2, sort_keys=True)+"\n"
    if args.output:
        with args.output.open("x") as fp:
            fp.write(data)
    print(data, end="")


if __name__ == "__main__":
    main()
