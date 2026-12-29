"""Rebuild width-18 local colour contradictions as ordinary Lean proofs.

Each theorem excludes one explicit tree mask and missing colour. Nothing from
the geometry enumeration or SAT solver is accepted as an axiom.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SIZE = 48
COUNT = 2079
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(test, msg):
    """Keep rejection checks active under python -O."""
    if not test:
        raise ValueError(msg)


def dependency_chain(goal, trail, db):
    """Delete propagations that the final conflict does not use."""
    available = {-v: () for v in goal}
    for i, key in enumerate(trail):
        needed = []
        unit = None
        for lit in db[key]:
            if -lit in available:
                needed.append(-lit)
            else:
                require(unit is None and lit not in available, "invalid unit")
                unit = lit
        require(unit not in available and (unit is None) == (i+1 == len(trail)),
                "invalid conflict position")
        available[unit] = (i, needed)
    todo, keep = [None], set()
    while todo:
        why = available[todo.pop()]
        if why and why[0] not in keep:
            keep.add(why[0])
            todo.extend(why[1])
    return [trail[i] for i in sorted(keep)]


def trim(clauses, lines):
    """Slice a previously validated proof backwards and renumber clauses."""
    db = dict(enumerate(clauses, 1))
    steps = {}
    for raw in lines:
        data = raw.split()
        if data[1] == "d":
            continue
        parts = [int(x) for x in data]
        k, z = parts[0], parts.index(0)
        require(k == len(db)+1 and parts[-1] == 0 and z < len(parts)-2, "addition")
        goal, trail = parts[1:z], parts[z+1:-1]
        steps[k] = dependency_chain(goal, trail, db)
        db[k] = goal
    require(steps and not db[len(db)], "missing contradiction")
    live = {len(db)}
    for i in reversed(steps):
        if i in live:
            live.update(steps[i])
    indices = sorted(live)
    new_id = {k: i for i, k in enumerate(indices, 1)}
    start, proof = [], []
    for k in indices:
        if k in steps:
            proof.append([new_id[k], *db[k], 0, *(new_id[t] for t in steps[k]), 0])
        else:
            start.append(db[k])
    return start, proof


def premises(clauses):
    """Decode hypotheses from the initial clauses in the proof slice."""
    banned, edges = set(), set()
    for clause in clauses:
        x = abs(clause[0])-1
        if clause[0] > 0:
            for c in range(4):
                if 4*(x//4)+c+1 not in clause:
                    banned.add((x//4, c))
        elif len(clause) == 1:
            banned.add(divmod(x, 4))
        else:
            y = -clause[1]-1
            if x//4 != y//4:
                edges.add((x//4, y//4))
    return sorted(banned), sorted(edges)


def witness(info, clauses):
    """Map each inequality to a specific field of the Lean view.

    Global cell ids include a column of padding on each side. Slot ids
    agree with PaletteView.lean. An open right-hand neighbour of a half
    window uses the label pointing across that cut.
    """
    from independent import _geometry
    order, spokes, pins = _geometry(info["rows"], info["width"])
    label = {k: i for i, k in enumerate(order)}

    def address(key):
        kind, *args = key
        if kind == "frame":
            return 0
        if kind == "pin":
            return args[0]
        if kind == "release":
            return 300+args[0]
        if kind == "open":
            return 1000+300*args[0]+args[0]+1
        require(kind == "edge", kind)
        return 1000+300*args[0]+args[1]

    steps = (-20, 20, -1, 1)
    contacts, reasons = {}, {}
    for x, star in sorted(spokes.items()):
        for a, source in enumerate(star):
            if source[0] == "pin":
                contacts[source[1]] = x
            for b in range(a+1, 4):
                reasons[label[source], label[star[b]]] = ("different", x, x+steps[a], x+steps[b])
    for x in pins:
        alt, retained = label["release", x], label["pin", x]
        reasons[alt, retained] = ("changed", x, contacts[x])
        for step in steps:
            y = x+step
            if y in contacts:
                for j, tag in ((alt, "release"), (retained, "proper")):
                    reasons[j, label["pin", y]] = (tag, x, contacts[x], y, contacts[y])

    result = [list(map(address, order))]
    banned, edges = premises(clauses)
    for i, a in banned:
        kind, *site = order[i]
        if kind == "frame":
            result.append(["fixed", i, a])
            continue
        require(kind in ("pin", "release"), "unexpected ban")
        x = site[0]
        tag = ("borderAlt" if kind == "release" else
               "absent" if a == info["missing"] else "border")
        result.append([tag, i, a, x, contacts[x]])
    for i, j in edges:
        tag, *args = reasons[i, j]
        result.append([tag, i, j, *args])
    return result


def statement(info):
    """Encode the bits from the exact prefix given to the SAT solver."""
    mask = sum(row << (20*(y+1)+1) for y, row in enumerate(info["rows"]))
    args = info["width"], len(info["rows"]), mask, info["missing"]
    name = f'case{info["index"]:04d}'
    view = " ".join(map(str, args))
    return (f"theorem {name} (v : Strip.PaletteView.View {view}) : False := by\n"
            f'  palette_proof "{name}.core"\n')


def convert(folder, info, work, independent):
    """Verify hashes, audit the geometry-to-clauses convention and extract the core."""
    i = info["index"]
    path = folder/f"{i:04d}.txt"
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == info["sha256"], "data changed")
    lines = raw.decode("ascii").splitlines()
    n, k = map(int, lines[0].split())
    require((n, k) == (info["n"], info["k"]), "clause count")
    initial = [tuple(map(int, x.split())) for x in lines[1:k+1]]
    independent(info["rows"], info["width"], info["missing"], n, initial)
    used, steps = trim(initial, lines[k+1:])
    reasons = witness(info, used)
    core = "\n".join(" ".join(map(str, line)) for line in [[n, len(used), len(reasons)], *reasons, *used, *steps])+"\n"
    (work/f"case{i:04d}.core").write_text(core)
    result = statement(info)
    return result, dict(initial=k, retained=len(used),
                        hints=sum(len(p)-p.index(0)-2 for p in steps),
                        core_sha256=sha256(core.encode()).hexdigest(),
                        theorem_sha256=sha256(result.encode()).hexdigest())


START = """import PaletteProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
namespace Strip.Palette18
"""
END = "end Strip.Palette18\n"
def block(start, cases, theorems):
    """Bundle the cases into a normal Lean list with a proof by cons."""
    source = START.replace("import PaletteProof", "import PaletteProof\nimport PaletteList")
    name = f"block{start:04d}"
    source += "".join(theorems)
    expressions, proofs = [], []
    for row in cases:
        # Pack each visible cell separately, independently of statement().
        mask = sum(1 << (20*(i+1)+j+1) for i, word in enumerate(row["rows"])
                   for j in range(row["width"]) if word & (1 << j))
        entry = (row["width"], len(row["rows"]), mask, row["missing"])
        expressions.append("⟨"+",".join(map(str, entry))+"⟩")
        proofs.append(f'PaletteList.cons case{row["index"]:04d} (by decide) (by decide) (')
    source += f"\ndef {name} : List PaletteList.Entry := [\n  "+",\n  ".join(expressions)+"]\n"
    source += f"theorem {name}_ok : PaletteList.Rejects {name} :=\n  "
    source += "\n  ".join(proofs)+"PaletteList.empty"+")"*len(proofs)+"\n"
    return source+END


def all_blocks(starts):
    """Join proofs in list order. The resulting table remains available to Lean."""
    imports = "".join(f"import Palette{i:04d}\n" for i in starts)
    body = "".join(f"PaletteList.join block{i:04d}_ok (\n  " for i in starts)
    table = "".join(f"block{i:04d} ++ (\n  " for i in starts)
    return (imports+"namespace Strip.Palette18\nset_option maxRecDepth 32000\n"
            "set_option maxHeartbeats 4000000\ndef entries : List PaletteList.Entry :=\n  "+
            table+"[]"+")"*len(starts)+"\ntheorem excludes : PaletteList.Rejects entries :=\n  "+
            body+"PaletteList.empty"+")"*len(starts)+
            f"\ntheorem count : entries.length = {COUNT} := by decide +kernel\n"+END)


STATIC = ["PaletteView", "PaletteProof", "PaletteList", "PaletteCoordinates",
          "PaletteGrid", "PaletteTransfer"]
CHECK = ["Palette18.count", "Palette18.excludes", "PaletteGrid.project",
         "PaletteTransfer.miss", "PaletteTransfer.avoids", "PaletteTransfer.reject",
         "PaletteTransfer.upper", "PaletteTransfer.six_checked", "PaletteTransfer.original",
         "PaletteTransfer.profile"]


def fingerprint(obj):
    """Canonical content digest, independent of file locations and build order."""
    return sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def inputs():
    """Take a snapshot of the Lean sources and all certificate producers."""
    import check_shapes
    paths, hashes, _ = check_shapes.extend(*check_shapes.inputs())
    files = sorted([p for p in HERE.iterdir() if p.suffix in (".py", ".cpp", ".lean")])
    require({p.stem for p in files if p.suffix == ".lean"} == set(STATIC), "module list")
    recorded = {p.name: sha256(p.read_bytes()).hexdigest() for p in files}
    return paths, fingerprint(hashes), recorded


def compile_all(work, args):
    """Start from empty import directories. Check proof terms and their dependencies."""
    import check_shapes
    import independent
    base = check_shapes.base
    paths, root_hash, recorded = inputs()
    exe = shutil.which(args.lean)
    require(exe, "Lean required")
    exe = os.path.abspath(exe)
    (work/"Strip").mkdir()
    shutil.copyfile(HERE.parents[1]/"lean-toolchain", work/"lean-toolchain")
    env = dict(os.environ, LEAN_PATH=str(work))
    env.pop("LEAN_SRC_PATH", None)

    def run(*cmd, invalid=False):
        p = subprocess.run([exe, "-DwarningAsError=true", "-s", "131072", *cmd],
                           cwd=work, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=1800, text=True)
        if invalid:
            require(p.returncode == 1 and "error:" in p.stdout, "accepted negative control")
        else:
            require(p.returncode == 0 and "sorry" not in p.stdout, (cmd, p.stdout[:1200]))
        return p.stdout

    def build(name, source=None):
        if source is None:
            if name in paths:
                f, data = paths[name]
                (work/f).write_bytes(data)
            else:
                f = name+".lean"
                (work/f).write_bytes((HERE/f).read_bytes())
        else:
            f = name+".lean"
            (work/f).write_text(source)
        require(not base.FORBIDDEN.search((work/f).read_text()), f)
        out = f[:-5]+".olean"
        run("-o", out, f)
        require((work/out).is_file(), out)
        print("Built", name, file=sys.stderr, flush=True)

    def audit(module, names):
        file = "Inspect"+module+".lean"
        (work/file).write_text("import "+module+"\n"+"".join(
            "#print axioms "+q+"\n" for q in names))
        output = run(file)
        found = {}
        for name in names:
            key = re.escape("'"+name+"'")
            hit = re.search(key+r" depends on axioms:\s*\[([^\]]*)\]", output)
            if hit:
                used = {x.strip() for x in hit.group(1).split(",")}
            else:
                require("'"+name+"' does not depend on any axioms" in output, name)
                used = set()
            require(used <= STANDARD, (name, used))
            found[name] = sorted(used)
        return found

    version = run("--version").strip()
    require("version "+base.VERSION+"," in version, version)
    build("Strip.PropTrace")

    def grid():
        # Truncate uses PropTrace and runs alongside the ordinary grid modules.
        with ThreadPoolExecutor(1) as pool:
            job = pool.submit(build, "Strip.Truncate")
            for key in paths:
                if key in base.DEPENDENCIES and key != "Strip.PropTrace":
                    build(key)
            job.result()
        for key in paths:
            if key not in base.DEPENDENCIES and key != "Strip.Truncate":
                build(key)

    def palette():
        # Recollect the exact solver transactions and verify the reference transcript.
        data = work/"raw"
        subprocess.run([sys.executable, "-B", "-O", str(HERE/"prepare.py"),
                        "--cadical", str(Path(args.cadical).resolve()), "--output", str(data)],
                       cwd=work, check=True, timeout=900, stdout=sys.stderr)
        blob = (data/"manifest.json").read_bytes()
        manifest = json.loads(blob)
        require(sha256(blob).hexdigest() ==
                "d723a128077a36db141be74c5430f165344fbc568546308135e50be4a8e93c42",
                "unexpected reference transcript")
        rows = manifest["cases"]
        require([x["index"] for x in rows] == list(range(COUNT)), "indices")
        keys = [(x["width"], x["missing"], tuple(x["rows"])) for x in rows]
        require(len(set(keys)) == COUNT, "duplicate keys")
        starts = list(range(0, COUNT, SIZE))
        totals, audits = [], {}
        for start in starts:
            cases = rows[start:start+SIZE]
            outputs = [convert(data, q, work, independent.audit) for q in cases]
            totals.extend(b for _, b in outputs)
            name = f"Palette{start:04d}"
            build(name, block(start, cases, [s for s, _ in outputs]))
            audits.update(audit(name, [f'Strip.Palette18.case{q["index"]:04d}' for q in cases]))
        require(len(audits) == COUNT, "missing case")
        build("PaletteAll", all_blocks(starts))
        controls = negative(work, data, rows[0], run)
        result = {k: sum(q[k] for q in totals) for k in ("initial", "retained", "hints")}
        result.update(manifest_sha256=sha256(blob).hexdigest(), case_count=len(rows),
                      cases_sha256=fingerprint(totals), case_axioms_sha256=fingerprint(audits),
                      case_axiom_sets=sorted({tuple(q) for q in audits.values()}),
                      solver_counts=manifest["solver_counts"], controls=controls,
                      generated_modules=len(starts)+1)
        return result

    for name in STATIC[:3]:
        build(name)
    with ThreadPoolExecutor(1) as pool:
        future = pool.submit(palette)
        grid()
        for name in STATIC[3:5]:
            build(name)
        report = future.result()
    build("PaletteTransfer")
    deps = audit("PaletteTransfer", ["Strip."+name for name in CHECK])
    require(inputs()[1:] == (root_hash, recorded), "source change during run")
    return dict(kernel="pass", compiler=version, report=report, audit=deps,
                shared_modules=len(paths), shared_source_sha256=root_hash,
                local_sources=recorded,
                scope="Concrete colour exclusions on critical boards. Geometric coverage, "
                      "the next count and the two-colour upper bounds remain open.")


def negative(work, data, first, run):
    """Keep the trace while deleting the mask, then truncate the trace itself."""
    import independent
    raw = (data/first["filename"]).read_text().splitlines()
    clauses = [tuple(map(int, x.split())) for x in raw[1:first["k"]+1]]
    result = independent.controls(first["rows"], first["width"], first["missing"],
                                  first["n"], clauses)
    src = START+statement(first)+END
    f = work/"Control.lean"
    f.write_text(src)
    run(f.name)
    edited = re.sub(r"(PaletteView.View \d+ \d+ )\d+", r"\g<1>0", src, count=1)
    require(edited != src, "missing control mutation")
    f.write_text(edited)
    msg = run(f.name, invalid=True)
    require("type mismatch" in msg.lower(), msg[:400])
    core = (work/"case0000.core").read_text().splitlines()
    require(len(core) > 2 and core[-1].split()[1] == "0", "no final contradiction")
    (work/"bad.core").write_text("\n".join(core[:-1])+"\n")
    f.write_text(src.replace("case0000.core", "bad.core"))
    msg = run(f.name, invalid=True)
    require("no empty clause" in msg or "invalid sizes" in msg, msg[:400])
    return dict(encoding=result, rejected_in_lean=["empty_mask", "missing_last_clause"])


def main():
    """Use an exclusive build directory. Retain it only when requested."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--cadical", required=True, type=Path)
    parser.add_argument("--keep", type=Path, help="new directory for generated .lean and proof files")
    parser.add_argument("--output", type=Path, help="new report file")
    args = parser.parse_args()
    sys.path.insert(0, str(HERE.parent))
    if args.keep:
        args.keep.mkdir()
        report = compile_all(args.keep.resolve(), args)
    else:
        with TemporaryDirectory() as folder:
            report = compile_all(Path(folder), args)
    result = json.dumps(report, sort_keys=True, indent=2)+"\n"
    if args.output:
        with args.output.open("x") as f:
            f.write(result)
    print(result, end="")


if __name__ == "__main__":
    main()
