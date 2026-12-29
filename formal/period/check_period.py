"""Rebuild the proof of least period six in an isolated Lean 4.22.0 tree.

The separate whole-board SAT run is deliberately outside the import graph.
Only the Lean modules and the proofs reconstructed by them can contribute.
"""
from __future__ import annotations

import argparse
import gzip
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
from shapes import check_shapes as prior
from period import generate

MODULES = """
ReleasePair InteriorCuts WholeBudget PaletteWindow PaletteRules Probes PaletteRead ColourDB MaskWindow MaskCut
MaskProject MaskUpper MaskProfile CutClauses CutDB PrefixFees FeeClauses
FeeDB WindowProof RejectB610 RejectA68 RejectA77 RejectB79 RejectB88
CapRows CapLock CapColour CapComb CapClose CapExtend CapExtendGrid CapShorten
Covered RepeatCuts SixPeriod
PackTile PackFees PackWindowDefs PackWindow PackLedger PackSum PackLowCost
PackFinite PackBill PackRange PackMirror PackNorth PackRows
CapDouble Ten Cap25 SeventyThree PackLimit LocalObstruction Period18 Start18
WholeProjection Review Early18 Balanced Bridge31 BridgeDB BranchLabel MiddleColumns
ColumnParity GlobalUpper
PinCuts ThinEnd CapGap HalfEnd HalfPaid HalfDown FirstCharge Block29 ShortCap SixtyEight
Final18 KDenial Verified18
""".split()
QUERIES = ["Strip.Verified18.results", "Strip.Review.results", "Strip.Final18.list", "Strip.Start18.inventory", "Strip.SeventyThree.inventory", "Strip.SixtyEight.inventory",
           "Strip.HalfEnd.down", "Strip.FirstCharge.cut", "Strip.ShortCap.piece",
           "Strip.PackLimit.inventory", "Strip.PackLimit.intervals", "Strip.PackLimit.budget",
           "Strip.WholeProjection.all38", "Strip.WholeBudget.Bounds.reject",
           "Strip.LocalObstruction.accepted", "Strip.LocalObstruction.fees"]


def inputs():
    """Freeze every input. Existing checkers own their original module lists."""
    paths, hashes, _ = prior.extend(*prior.inputs())
    more = {"Strip.Transfers": HERE.parent / "Strip/Transfers.lean"}
    for key in MODULES:
        more["Strip."+key] = HERE / "Strip" / (key+".lean")
    require({p.stem for p in (HERE/"Strip").rglob("*.lean")} == set(MODULES),
            "unexpected source inventory")
    require(generate.source() == (HERE/"Strip/FeeClauses.lean").read_bytes(),
            "different generated clauses")
    for key, path in more.items():
        data = path.read_bytes()
        text = data.decode("utf8")
        file = key.replace(".", "/")+".lean"
        require(key not in paths and not base.FORBIDDEN.search(text), key)
        require(all(d in paths for d in re.findall(r"^import (.*)$", text, re.M)),
                "incorrect imports in "+key)
        if key == "Strip.Transfers":
            base.screen(key, text)
        paths[key] = (file, data)
        hashes[path.relative_to(HERE.parent).as_posix()] = base.digest(data)
    for p in (Path(__file__), HERE/"generate.py", HERE/"generate_cap.py", HERE/"Inspect.lean",
              HERE/"InspectBridge.lean", HERE/"bridge31.lrat.gz", HERE/"whole/rup.cpp"):
        hashes[p.relative_to(HERE.parent).as_posix()] = base.digest(p.read_bytes())
    return paths, hashes


def execute(exe, root, name, *, build=False, negative=None):
    """No shared module search path. Fail closed on warnings or partial checks."""
    env = dict(os.environ, LEAN_PATH=str(root))
    env.pop("LEAN_SRC_PATH", None)
    args = [exe, "-DwarningAsError=true", "-s", "524288"]
    obj = (root/name).with_suffix(".olean")
    if build:
        require(not obj.exists(), "existing object "+name)
        args += ["-o", str(obj)]
    result = subprocess.run([*args, name], cwd=root, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=5400)
    if negative:
        require(result.returncode != 0 and negative in result.stdout,
                "negative control failed "+name+"\n"+result.stdout[:1000])
    else:
        require(result.returncode == 0 and "sorry" not in result.stdout and
                (not build or obj.is_file()), name+"\n"+result.stdout[:1800])
    return result.stdout


def compile_tree(exe, root, paths):
    """Build one large independent truncation in parallel with small modules."""
    def build(key):
        file, data = paths[key]
        print("Checking", key, flush=True)
        (root/file).write_bytes(data)
        output = execute(exe, root, file, build=True)
        if key.startswith("Strip.Reject"):
            print(output.strip(), flush=True)

    (root/"bridge31.lrat").write_bytes(gzip.decompress((HERE/"bridge31.lrat.gz").read_bytes()))
    build("Strip.PropTrace")
    with ThreadPoolExecutor(1) as pool:
        future = pool.submit(build, "Strip.Truncate")
        for key in paths:
            if key in ("Strip.PropTrace", "Strip.Truncate"):
                continue
            if "import Strip.Truncate" in paths[key][1].decode("utf8"):
                future.result()
            build(key)
        future.result()


def bridge(exe, root):
    """Check the input in Lean, then use a second, independent RUP replay."""
    (root/"InspectBridge.lean").write_bytes((HERE/"InspectBridge.lean").read_bytes())
    out = execute(exe, root, "InspectBridge.lean")
    require("Checked all bridge clauses" in out, out[:500])
    cnf = root/"bridge31.cnf"
    certificate = (root/"bridge31.lrat").read_bytes()
    require(certificate == gzip.decompress((HERE/"bridge31.lrat.gz").read_bytes()),
            "different hint stream")
    checker = root/"rup"
    subprocess.run(["c++", "-std=c++17", "-O3", str(HERE/"whole/rup.cpp"),
                    "-o", str(checker)], check=True, timeout=120)
    def run(proof):
        return subprocess.run([str(checker), str(cnf)], input=proof+b"s UNSATISFIABLE\n",
                              capture_output=True, timeout=180)
    replay = run(certificate)
    require(replay.returncode == 0, replay.stderr[:500])
    result = json.loads(replay.stdout)
    require(result["additions"] == 63618 and result["hints"] == 986158, "wrong proof")
    before, last, _ = certificate.rsplit(b"\n", 2)
    require(last.split()[1] == b"0", "missing empty clause")
    require(run(before+b"\n").returncode != 0, "accepted missing conclusion")
    result.update(cnf=base.digest(cnf.read_bytes()), proof=base.digest(certificate))
    return result


def audit(exe, root, paths, hashes):
    """Audit declarations, every initial clause and two deliberately false proofs."""
    for file, data in paths.values():
        require((root/file).read_bytes() == data, "source changed "+file)
        require((root/file).with_suffix(".olean").is_file(), "missing object "+file)
    (root/"Inspect.lean").write_bytes((HERE/"Inspect.lean").read_bytes())
    print("Type checking initial clauses", flush=True)
    out = execute(exe, root, "Inspect.lean")
    inspected = {}
    for a, b, n, c in re.findall(r"^checked (\d+) (\d+) (\d+) (\d+)$", out, re.M):
        inspected[a+"+"+b] = dict(atoms=int(n), clauses=int(c))
    require(set(inspected) == {"6+10", "6+8", "7+7", "7+9", "8+8"}, out[:1000])
    # The all-zero neighbourhood has fee two. Raising the bound to three must fail.
    bad = """import Strip.LocalNine
example : 3 ≤ Strip.LocalNine.charge false false false false false
    false false false false false := by decide
"""
    (root/"BadFee.lean").write_text(bad)
    execute(exe, root, "BadFee.lean", negative="decide")
    # A window without the exceptional shape can be a straight comb.
    text = (root/"Strip/WindowProof.lean").read_text()
    text = text.replace("Strip.WindowProof", "Strip.NoCuts")
    text = text.replace("let mask := CutDB.add", "let _mask := CutDB.add")
    text = text.replace("v *> mask *> colours", "v *> colours")
    (root/"Strip/NoCuts.lean").write_text(text)
    execute(exe, root, "Strip/NoCuts.lean", build=True)
    test = (root/"Strip/RejectA68.lean").read_text().replace("Strip.WindowProof", "Strip.NoCuts")
    (root/"Missing.lean").write_text(test)
    execute(exe, root, "Missing.lean", negative="no refutation: 10")
    paired = bridge(exe, root)
    print("Auditing the combined theorem and inventories", flush=True)
    audit_text = "import Strip.Verified18\nimport Strip.PackLimit\nimport Strip.LocalObstruction\n"+"".join("#print axioms "+q+"\n" for q in QUERIES)
    (root/"Audit.lean").write_text(audit_text)
    result = execute(exe, root, "Audit.lean")
    old = base.PUBLIC
    try:
        base.PUBLIC = QUERIES
        deps = base.read_axioms(result)
    finally:
        base.PUBLIC = old
    require(inputs()[1] == hashes, "input changed during the audit")
    return dict(axioms=deps, initial=inspected, bridge=paired,
                controls=["BadFee", "NoCuts", "MissingBridgeConclusion"],
                kernel="pass", modules=len(paths), sha256=hashes,
                scope="Least eventual shift 6. All 38 tests. Least odd onset in [17,61]. "
                      "Onset 25 remains equivalent to nine two-colour comparisons.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    paths, hashes = inputs()
    exe = shutil.which(args.lean)
    require(exe, "Lean required")
    exe = os.path.abspath(exe)
    version = subprocess.check_output([exe, "--version"], text=True).strip()
    require("version "+base.VERSION+"," in version, version)
    with tempfile.TemporaryDirectory(prefix="period18-") as tmp:
        root = Path(tmp)
        (root/"Strip").mkdir()
        shutil.copyfile(HERE.parent/"lean-toolchain", root/"lean-toolchain")
        compile_tree(exe, root, paths)
        report = audit(exe, root, paths, hashes)
    report["compiler"] = version
    if args.check:
        expected = json.loads(args.check.read_text())
        require("version "+base.VERSION+"," in expected["compiler"], "report version")
        require(dict(expected, compiler=version) == report, "audit differs")
    data = json.dumps(report, indent=2, sort_keys=True)+"\n"
    if args.output:
        with args.output.open("x") as f:
            f.write(data)
    print(data, end="")


if __name__ == "__main__":
    main()
