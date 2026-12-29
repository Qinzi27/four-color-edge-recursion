"""Reproduce the finite end tests for width 18, three pin colours and C <= 26.

The calculation assumes the sharp local charge bound J <= C+2 <= 28,
the six-unit lower bound on each corner, the tree and pin necessities
listed below, and two disjoint eleven-row ends. Lean proves the grid implications separately.
There is no kernel proof of this enumeration or of the CNF translation. An accepted profile may have no global
realization. Every colour-based rejection requires a checked LRAT trace.

A. Each end costs 12..14. At cost <=13 verify six centres on row 1 and
no horizontal edge. At cost <=14 verify six centres on row 6 and at most
two centres touched by horizontal edges. For a centre untouched at both
ends, connectivity forces a horizontal exit from its vertically supported
vertices, paying one unit in the middle. Thus the required middle cost
for 14+14, 14+(<=13), (<=13)+(<=13) is at least 2, 4, 6 respectively,
while the available budgets are at most 0, 2, 4.

B. An end costs 15..16. The opposite end costs <=13 and the middle <=1.
A nonempty horizontal run pays at both endpoints, so horizontal edges are
confined to the expensive end. Connectivity from the opposite centres then
forces those centres on inward rows 11 and 12, exactly them on row 12,
and a horizontal crossing of each cut between columns 2 and 17 in the end.
Test these necessary mask conditions without general connectivity tests.

Coordinates in code start at zero. Column zero is the low bit. Mask rows
are ordered inward, with the left or right true side first in half windows.
Run with Python 3.10+, a C++17 compiler and CaDiCaL with ASCII LRAT output.
"""

import argparse
from collections import defaultdict
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import replay

PLAN = {
    "version": 1,
    "scope": "finite necessary conditions, external computation only",
    "height_min": 23, "width": 18, "C_max": 26, "J_max": 28,
    "charged_half": [11, 9], "input_rectangle": [12, 10],
    "corner_min": 6,
    "traversals": ["forward with pending fees", "reverse without pending fees"],
    "traversal_check": "require identical projected sets for every call",
    "row_mask": "least significant bit on first side, first row at the true rim",
    "symmetry": "reflect equal-budget pairs, orient unequal pairs cheaper first",
    "missing_pin_colours": [0, 3], "frame_colour": 0,
    "palette_prefixes": [4, 6, 8, 10, 11],
    "expected_halves": {"A6": 44, "A7": 2714, "A8": 58,
                        "B6": 6, "B7": 644, "B8": 14252, "B9": 234},
    "expected_viable_B_halves": {"B6": 0, "B7": 16},
    "pair_counts": "paired, after palette, after rectangle. A67 skips both, B skips rectangle",
    "expected_pairs": {"A67": [4, 4, 4], "A77": [285, 25, 24], "A68": [64, 34, 34],
                       "B79": [234, 0, 0], "B88": [2701, 0, 0]},
    "reference_solver": "2.1.2",
    "reference_replay": {"SAT": 574, "UNSAT": 2079, "hints": 1753153},
    "small_windows": [["square", 3, 3], ["wide", 2, 4], ["tall", 4, 2]],
    "small_budget": 9,
    "compiler_options": ["-O3", "-std=c++17", "-Wall", "-Wextra"],
    "solver_options": ["-q", "--seed=0", "--lrat", "--no-binary"],
    "seconds_total": 600, "seconds_enumeration": 180, "seconds_solver": 15,
    "max_trace_bytes": 16 * 1024 * 1024,
}
CENTRES = (1, 4, 7, 10, 13, 16)
CENTRE_MASK = sum(1 << j for j in CENTRES)
require = replay.require


def digest(data):
    """Hash ordered integer profiles or a JSON-compatible plan."""
    return sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def describe(boxes):
    """Record complete set size and fingerprint, independent of traversal order."""
    return {"count": len(boxes), "sha256": digest(sorted(boxes))}


def execute(command, deadline, seconds, data=""):
    """Treat timeouts and unrecognized statuses as inconclusive."""
    replay.clock(deadline)
    return subprocess.run(command, text=True, input=data, capture_output=True,
                          timeout=min(seconds, deadline-monotonic()))


def reflect_seam(rows, width=9):
    """Pack the opposite half's ordered columns W-1,W as a base-four word."""
    result = 0
    for row in rows:
        result = 4*result + 2*((row >> (width-1)) & 1) + (row >> width)
    return result


def seam(rows, width=9):
    """Keep the same two columns in this half's local order."""
    return sum((row >> (width-1)) << (2*i) for i, row in enumerate(reversed(rows)))


def inspect_geometry(rows, height, width):
    """Independent coordinate check of a complete mask including the input row.

    A tree cell pays the true rim indicator plus 2-h-v+h*v. A non-tree
    cell pays two if unsupported, otherwise d-1 minus the number of bends.
    A negative pin charge, a filled square, a corner tree or an isolated
    tree is forbidden. No charge is levied beyond the two artificial cuts.
    """
    tree = {(y, x) for y, row in enumerate(rows)
            for x in range(width+1) if row & (1 << x)}
    if (0, 0) in tree:
        return None
    # Five rim pins, five consecutive tree points in the next line and
    # a tree contact inward at the middle form the excluded fork.
    for points, length in ((tree, width), ({(x, y) for y, x in tree}, height)):
        for y, x in points:
            if y == 2 and 2 <= x <= length-2 and all(
                    (0, j) not in points and (1, j) in points for j in range(x-2, x+3)):
                return None
    bill = 0
    for y, x in product(range(height), range(width)):
        horizontal = [j for j in (x-1, x+1) if (y, j) in tree]
        vertical = [i for i in (y-1, y+1) if (i, x) in tree]
        h, v = len(horizontal), len(vertical)
        bends = sum(z in tree for z in product(vertical, horizontal))
        if (y, x) in tree:
            if bends or h+v == 0:
                return None
            bill += int(y == 0 or x == 0) + (2-h, 1, h)[v]
        elif h+v == 0:
            bill += 2
        elif bends < h+v:
            bill += h+v-1-bends
        else:
            return None
    return bill


def enumerate_boxes(binary, mode, cap, deadline, height=11, width=9, words=None):
    """Check the C++ projection with a separate evaluation of each witness.

    The two C++ traversals share a stencil and reject a mismatch of the
    entire projected sets. The coordinate oracle below uses a different
    stencil and checks the retained input row, including both fork directions.
    """
    if words is not None:
        require(words, "empty opposing seam set")
    inp = "\n".join(map(str, sorted(words or ())))
    res = execute([binary, mode, str(cap)], deadline, PLAN["seconds_enumeration"], inp)
    res.check_returncode()
    boxes = set()
    for line in res.stdout.splitlines():
        rows = tuple(map(int, line.split()))
        require(len(rows) == height+1 and all(0 <= m < 2**(width+1) for m in rows),
                ("malformed window", mode, cap, rows))
        bill = inspect_geometry(rows, height, width)
        require(bill is not None and bill <= cap, ("invalid fee", mode, rows, bill))
        box = rows[:-1]
        require(box not in boxes, ("duplicate", box))
        if words is not None:
            require(seam(box, width) in words, ("unmatched seam", box))
        if mode == "B":
            require(rows[11] == 146 and rows[10] & 146 == 146, ("boundary", rows))
            require(all(any((r >> j) & 3 == 3 for r in box) for j in range(1, 9)),
                    ("cut", box))
        boxes.add(box)
    replay.clock(deadline)
    return boxes


def small_windows(binary, deadline):
    """Exhaust every binary grid of three shapes, including the free cuts."""
    results = {}
    for name, h, w in PLAN["small_windows"]:
        cap = PLAN["small_budget"]
        oracle = set()
        for rows in product(range(2**(w+1)), repeat=h+1):
            cost = inspect_geometry(rows, h, w)
            if cost is not None and cost <= cap:
                oracle.add(rows[:-1])
        require(oracle == enumerate_boxes(binary, name, cap, deadline, h, w),
                ("small-window mismatch", name))
        # Repeat on a nontrivial subset of seams, testing prefix pruning.
        words = set(sorted({seam(r, w) for r in oracle})[::3])
        selected = {r for r in oracle if seam(r, w) in words}
        require(0 < len(selected) < len(oracle) and
                selected == enumerate_boxes(binary, name, cap, deadline, h, w, words),
                ("small seam mismatch", name))
        results[name] = dict(describe(oracle), restricted=len(selected),
                             assignments=2**((h+1)*(w+1)))
    return results


def join(left, right):
    """Match both shared columns in all retained rows, modulo reflection.

    Only the first eleven rows are paired. Independent final-row witnesses
    in A may admit extra pairs. In B the twelfth row is fixed on both sides.
    """
    by_seam = defaultdict(list)
    for w in left:
        by_seam[seam(w)].append(w)
    reverse = [int(f"{x:09b}"[::-1], 2) << 9 for x in range(512)]
    pairs = set()
    for b in right:
        for a in by_seam[reflect_seam(b)]:
            if left is right and b > a:
                continue
            rows = tuple((x & 511) | reverse[y & 511] for x, y in zip(a, b))
            require(all((r & 1023) == x and (int(f"{r:018b}"[::-1], 2) & 1023) == y
                        for r, x, y in zip(rows, a, b)), "incorrect seam")
            pairs.add(rows)
    return pairs


COLOURS = set(range(4))


def around(y, x):
    """Directions in a fixed order, including positions outside the window."""
    return ((y-1, x), (y+1, x), (y, x-1), (y, x+1))


def rim(y, x):
    """The right cut of a ten-column partial profile is artificial."""
    return y == 0 or x == 0 or x == 17


def one_hot(base, domain):
    """Colour i uses literal base+i+1. Select exactly one allowed colour."""
    yield tuple(base+i+1 for i in sorted(domain))
    for i, j in combinations(range(4), 2):
        yield (-(base+i+1), -(base+j+1))
    for i in sorted(COLOURS-domain):
        yield (-(base+i+1),)


def different(a, b):
    """For each colour prevent both endpoints from using it."""
    for i in range(4):
        yield (-(a+i+1), -(b+i+1))


def audit_colours():
    """Truth tables of all possible domains and the inequality relation."""
    tests = 0
    for mask in range(1, 16):
        domain = {i for i in range(4) if mask & (1 << i)}
        clauses = list(one_hot(0, domain))
        for bits in range(16):
            chosen = {j+1 for j in range(4) if bits & (1 << j)}
            direct = len(chosen) == 1 and next(iter(chosen))-1 in domain
            require(replay.accepts(clauses, chosen) == direct, ("domain", mask, bits))
            tests += 1
    for i, j in product(range(4), repeat=2):
        require(replay.accepts(different(0, 4), {i+1, j+5}) == (i != j), "inequality")
        tests += 1
    return tests


class Palette:
    """Necessary directional colours, neighbouring pins and single-pin release.

    Rename the frame colour to zero. Up to permutation of the other three
    colours an absent pin colour is zero or three. At each visible tree
    site the incident colours are distinct. Tree neighbours share one edge
    and directions towards the same pin share a colour. A released pin
    must have a different available colour, since otherwise a completion
    after release would also solve the original impossible assignment.
    """

    def __init__(self, rows, width, missing):
        self.n = 0
        self.clauses = []
        self.width = width
        self.missing = missing
        self.tree = {(i, j) for i, row in enumerate(rows)
                     for j in range(width) if row & (1 << j)}
        self.stars, self.pins, self.releases = {}, {}, {}
        edges = {}
        frame = self.new({0})
        for site in sorted(self.tree):
            if site[0] == len(rows)-1:
                continue  # The final row supplies inputs but has no star.
            star = []
            for point in around(*site):
                i, j = point
                if i < 0 or j < 0 or j == 18:
                    value = frame
                elif j == width:
                    value = self.new(COLOURS)  # unspecified artificial cut
                elif point in self.tree:
                    edge = tuple(sorted((site, point)))
                    if edge not in edges:
                        edges[edge] = self.new(COLOURS)
                    value = edges[edge]
                else:
                    if point not in self.pins:
                        allowed = COLOURS-{missing}-({0} if rim(i, j) else set())
                        self.pins[point] = self.new(allowed)
                    value = self.pins[point]
                star.append(value)
            self.stars[site] = star
            for a, b in combinations(star, 2):
                self.clauses.extend(different(a, b))
        for point, pin in self.pins.items():
            alt = self.new(COLOURS-{0} if rim(*point) else COLOURS)
            self.releases[point] = alt
            self.clauses.extend(different(alt, pin))
            for q in around(*point):
                if q in self.pins:
                    if point < q:
                        self.clauses.extend(different(pin, self.pins[q]))
                    self.clauses.extend(different(alt, self.pins[q]))

    def new(self, domain):
        """Reserve a colour variable and its four Boolean indicators."""
        base = self.n
        self.n += 4
        self.clauses.extend(one_hot(base, domain))
        return base

    def dimacs(self):
        """Return canonical clause bytes for the solver and input hash."""
        header = f"p cnf {self.n} {len(self.clauses)}\n"
        return (header+"".join(" ".join(map(str, c))+" 0\n" for c in self.clauses)).encode()

    def verify_model(self, stdout):
        """Check the solver's model and decode the actual colour constraints."""
        model = {int(x) for line in stdout.splitlines() if line.startswith("v ")
                 for x in line.split()[1:] if x != "0"}
        require(all(-x not in model for x in model) and
                all(any(x in model for x in c) for c in self.clauses), "bad SAT model")
        colour = {}
        for base in range(0, self.n, 4):
            hits = [i for i in range(4) if base+i+1 in model]
            require(len(hits) == 1, "ambiguous colour")
            colour[base] = hits[0]
        incident = {}
        for z, star in self.stars.items():
            require({colour[v] for v in star} == COLOURS, "incomplete star")
            for q, v in zip(around(*z), star):
                if min(q) < 0 or q[1] == 18:
                    require(colour[v] == 0, "frame")
                elif q[1] < self.width:
                    if q in self.tree:
                        edge = frozenset((z, q))
                        require(incident.setdefault(edge, colour[v]) == colour[v], "tree edge")
                    else:
                        require(colour[v] == colour[self.pins[q]], "pin incidence")
        for z, pin in self.pins.items():
            blocked = {colour[self.pins[q]] for q in around(*z) if q in self.pins}
            if rim(*z):
                blocked.add(0)
            require(colour[pin] not in blocked | {self.missing}, "pin palette")
            require(colour[self.releases[z]] not in blocked | {colour[pin]}, "pin release")


class Solver:
    """Share identical prefixes, recording all distinct solver transactions."""

    def __init__(self, binary, temp, deadline):
        self.binary = binary
        self.deadline = deadline
        self.source, self.proof = temp/"palette.cnf", temp/"proof.lrat"
        self.cache = {}
        self.totals = {"SAT": 0, "UNSAT": 0, "hints": 0}
        self.transcript = sha256()

    def possible(self, rows, width, missing):
        """An invalid trace or interrupted solver cannot remove a candidate."""
        key = (rows, width, missing)
        if key in self.cache:
            return self.cache[key]
        instance = Palette(rows, width, missing)
        raw = instance.dimacs()
        self.source.write_bytes(raw)
        self.proof.unlink(missing_ok=True)
        cmd = [self.binary, *PLAN["solver_options"], self.source, self.proof]
        result = execute(cmd, self.deadline, PLAN["seconds_solver"])
        require(result.returncode in (10, 20), ("solver failed", key, result.stderr[:200]))
        sat = result.returncode == 10
        if sat:
            instance.verify_model(result.stdout)
            self.totals["SAT"] += 1
            evidence = b"SAT"
        else:
            require(self.proof.stat().st_size <= PLAN["max_trace_bytes"], "trace too large")
            with self.proof.open(encoding="ascii") as source:
                audit = replay.check_lrat(instance.clauses, instance.n, source, self.deadline)
            self.totals["UNSAT"] += 1
            self.totals["hints"] += audit["hints"]
            evidence = self.proof.read_bytes()
        self.transcript.update(bytes.fromhex(digest(key)))
        self.transcript.update(sha256(raw).digest())
        self.transcript.update(sha256(evidence).digest())
        self.cache[key] = sat
        return sat

    def filter(self, candidates, width):
        """Use a fixed missing colour across all prefixes for each attempt."""
        return {w for w in sorted(candidates)
                if any(all(self.possible(w[:h], width, m) for h in PLAN["palette_prefixes"])
                       for m in PLAN["missing_pin_colours"])}


def rectangle(rows):
    """The perimeter at rows 2..5 and columns 5..14 is a forbidden cycle."""
    return all(rows[i] & (1023 << 4) == 1023 << 4 for i in (1, 4)) and all(
        rows[i] & (513 << 4) == 513 << 4 for i in (2, 3))


def touched(rows):
    """Count distinct centre columns incident to at least one horizontal edge."""
    return sum(any(r & (1 << c) and r & (5 << (c-1)) for r in rows) for c in CENTRES)


def budget_splits():
    """Audit all unordered end budgets, including the cheapest 6+10 split.

    A vertically supported centre untouched at both ends must pay in the
    middle. A vertical exit from the supported points in its column would
    make the next point supported as well, so the exit must be horizontal.
    The touched centre sets may overlap, making the lower bound stronger.
    """
    result = []
    minimum, total = 2*PLAN["corner_min"], PLAN["J_max"]
    for a in range(minimum, total//2+1):
        for b in range(a, total-a+1):
            upper = total-a-b
            item = {"end_costs": [a, b], "middle_max": upper}
            if b <= 14:
                lower = len(CENTRES) - sum(2 for v in (a, b) if v == 14)
                require(upper < lower, ("uncovered split A", a, b))
                item.update(case="A", middle_min=lower)
            else:
                require(a <= 13 and upper <= 1, ("uncovered split B", a, b))
                # Cost six is tested in isolation, irrespective of the
                # opposite budget. Only costs seven and eight need pairing.
                parts = [[x, b-x] for x in range(PLAN["corner_min"], b//2+1)]
                require(all(x == 6 or (x == 7 and y <= 9) or x == y == 8
                            for x, y in parts), ("uncovered half split", b))
                item.update(case="B", expensive_halves=parts)
            result.append(item)
    return result


def check_ends(engine, solver, deadline):
    """Check the two cost splits. The reference counts detect changes in scope."""
    report = {"halves": {}, "pairs": {}}

    def half(label, other=None):
        words = {reflect_seam(w) for w in other} if other is not None else None
        boxes = enumerate_boxes(engine, label[0], int(label[1]), deadline, words=words)
        info = describe(boxes)
        if words is not None:
            info["seams"] = describe(words)
        if label in ("B6", "B7"):
            boxes = solver.filter(boxes, 10)
            info["palette"] = describe(boxes)
        report["halves"][label] = info
        return boxes

    def paired(label, left, right):
        cases = join(left, right)
        info = {"input": describe(cases)}
        if label == "A67":
            # No palette or rectangle filtering in this cheap-end test.
            for w in cases:
                require(w[0] == CENTRE_MASK and not any(r & (r >> 1) for r in w),
                        ("cheap end failed", w))
            counts = [len(cases)] * 3
        else:
            viable = solver.filter(cases, 18)
            info["palette"] = describe(viable)
            if label[0] == "A":
                rejected = {w for w in viable if rectangle(w)}
                info["rectangles"] = sorted(rejected)
                keep = viable - rejected
                for w in keep:
                    require(w[5] & CENTRE_MASK == CENTRE_MASK and touched(w) <= 2,
                            ("row six or touched centres failed", label, w))
                info["kept"] = describe(keep)
            else:
                require(not viable, ("unresolved expensive end", label, min(viable, default=())))
                keep = viable
            counts = [len(cases), len(viable), len(keep)]
        info["counts"] = counts
        report["pairs"][label] = info

    # Every half costs at least six. Orient the cheaper half first.
    # For a total <=13 this gives 6+7. For <=14 use 6+8 or 7+7.
    a6, a7 = half("A6"), half("A7")
    paired("A67", a6, a7)
    paired("A77", a7, a7)
    paired("A68", a6, half("A8", a6))

    # For <=16, first rule out a cheaper half of cost <=6. Each surviving
    # half of cost <=7 must then cost seven, leaving at most nine opposite.
    # If neither half costs <=7, both must cost eight.
    require(not half("B6"), "unresolved expensive half of cost six")
    b7 = half("B7")
    paired("B79", b7, half("B9", b7))
    b8 = half("B8")
    paired("B88", b8, b8)

    observed = {
        "halves": {k: v["count"] for k, v in report["halves"].items()},
        "viable_B_halves": {k: v["palette"]["count"] for k, v in report["halves"].items()
                            if "palette" in v},
        "pairs": {k: v["counts"] for k, v in report["pairs"].items()},
    }
    for key, values in observed.items():
        require(values == PLAN["expected_"+key], ("reference mismatch", key, values))
    report["reference_counts_match"] = True
    report["traversals_agree"] = True
    report["solver_counts"] = solver.totals
    report["solver_transcript_sha256"] = solver.transcript.hexdigest()
    return report


def run(compiler, cadical):
    """Compile in a fresh temporary directory and replay all colour refutations."""
    deadline = monotonic() + PLAN["seconds_total"]
    version = execute([cadical, "--version"], deadline, 10)
    version.check_returncode()
    cpp = HERE/"enumerate.cpp"
    sources = {p.name: sha256(p.read_bytes()).hexdigest()
               for p in (Path(__file__), cpp, Path(replay.__file__))}
    report = {"plan": PLAN, "plan_sha256": digest(PLAN), "sources_sha256": sources,
              "cadical": version.stdout.strip(), "proof_controls": replay.proof_controls(deadline),
              "colour_assignments": audit_colours(), "budget_splits": budget_splits()}
    with TemporaryDirectory() as directory:
        temp = Path(directory)
        engine = temp/"enumerate"
        compiled = execute([compiler, *PLAN["compiler_options"], cpp, "-o", engine], deadline, 60)
        require(compiled.returncode == 0, ("compilation failed", compiled.stderr))
        report["small_windows"] = small_windows(engine, deadline)
        report.update(check_ends(engine, Solver(cadical, temp, deadline), deadline))
    # SAT/UNSAT counts are independent of proof search order. The number
    # of RUP hints can differ across solver versions or builds.
    for key in ("SAT", "UNSAT"):
        require(report["solver_counts"][key] == PLAN["reference_replay"][key],
                ("palette result count changed", key))
    report["reference_hints_match"] = report["solver_counts"]["hints"] == (
        PLAN["reference_replay"]["hints"])
    replay.clock(deadline)
    return dict(report, status="pass")


def main():
    """Write a new report, replay a frozen one or print to stdout."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, help="C++17 compiler, default c++ on PATH")
    parser.add_argument("--cadical", type=Path, help="local CaDiCaL, default cadical on PATH")
    outputs = parser.add_mutually_exclusive_group()
    outputs.add_argument("--output", type=Path)
    outputs.add_argument("--check", type=Path)
    args = parser.parse_args()
    compiler = args.compiler or shutil.which("c++")
    cadical = args.cadical or shutil.which("cadical")
    require(compiler and cadical, "supply a C++17 compiler and CaDiCaL")
    data = json.dumps(run(compiler, cadical), sort_keys=True, indent=2) + "\n"
    if args.output:
        with args.output.open("x", encoding="utf-8") as dst:
            dst.write(data)
    elif args.check:
        require(data.encode() == args.check.read_bytes(), "replay mismatch")
        print("PASS", args.check.name)
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
