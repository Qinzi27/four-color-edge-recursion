"""Render two geometry-only test cases from sealed raw labelled contacts.

All non-frame polygons use the actual stroke endpoints. The tint denotes
a geometric belt, not an assigned color. No solver or oracle is invoked.
"""

from argparse import ArgumentParser
from collections import defaultdict
from html import escape
from pathlib import Path
import sys
from xml.etree import ElementTree

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.guard_maps import DEFAULT, check_segments, cycle, path, read_report, reference, require, shore_pair

FIGURE = ROOT / "docs/figures/guard-maps-2026-12-23.svg"
FILL = {"U": "#d2ede8", "V": "#cde1f8", "W": "#eddcf9", "h": "#ffdfad", "r": "#f0f3f6"}


def polygon(lines):
    """Recover the single clockwise boundary of one bounded face."""
    graph = defaultdict(set)
    for u, v in lines:
        graph[u].add(v)
        graph[v].add(u)
    require(len(graph) == len(lines) and all(len(x) == 2 for x in graph.values()), "not a cycle")
    start = min(graph)
    order = [start, min(graph[start])]
    while order[-1] != start:
        nxt, = graph[order[-1]]-{order[-2]}
        require(nxt == start or nxt not in order, "not a simple cycle")
        order.append(nxt)
    order.pop()
    require(len(order) == len(graph), "not connected")
    if sum(u[0]*v[1]-v[0]*u[1] for u, v in zip(order, order[1:]+order[:1])) < 0:
        order.reverse()
    return order


def anchor(points):
    """Keep a three-character box inside even the concave annular faces."""
    x, y = [round(sum(coord)/len(points)) for coord in zip(*points)]
    # A vertex average can lie in the notch of a belt polygon. These
    # adjustments mirror the hand-set labels across both symmetry axes.
    dx, dy = x-450, y-300
    if abs(dx) == abs(dy) == 113:
        x, y = 450+(166 if dx > 0 else -166), 300+(73 if dy > 0 else -73)
    if abs(dx) == 177:
        x = 450+(192 if dx > 0 else -192)
    if abs(dx) == 88:
        y += 12 if dy > 0 else -12
    if abs(dx) == 111:
        x = 450+(138 if dx > 0 else -138)
    if abs(dy) == 111:
        y = 300+(138 if dy > 0 else -138)
    box = [(x-22, y-13), (x+22, y-13), (x+22, y+13), (x-22, y+13)]
    require(not set(points) & set(box), "label touches vertex")
    check_segments(cycle(points)+cycle(box))
    # Test a ray to the right. The half-open y interval handles vertices.
    crossings = 0
    for a, b in cycle(points):
        if (a[1] > y) != (b[1] > y):
            side = (b[0]-a[0])*(y-a[1]) - (b[1]-a[1])*(x-a[0])
            crossings += int(side*(b[1]-a[1]) > 0)
    require(crossings % 2 == 1, "label is outside")
    return x, y


def render(stem):
    """Verify both archived sources, then reconstruct every plotted cell."""
    index = read_report(path(stem, "index.json"))
    require(index["status"] == "passed" and not index["coloring_performed"], "geometry not certified")
    planfile, archive = [path(stem, s) for s in ("plan.json.gz", "inputs.json.gz")]
    require(index["files"] == [reference(planfile), reference(archive)], "changed archive")
    plan, data = read_report(planfile), read_report(archive)
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1900" height="998" viewBox="0 0 1900 998">',
           '<title>两个 36 笔地图的真实面标识 / Two 36-stroke maps with verified face IDs</title>',
           '<desc>Both maps have 15 faces including a pinned exterior and 37 simplified face contacts. '
           'Tints indicate annular belts. They are not proposed colorings.</desc>',
           '<style>text{font-family:Arial,"Microsoft YaHei",sans-serif;fill:#163047}</style>',
           '<rect width="1900" height="998" fill="#fafbfc"/>']

    def label(x, y, text, size, weight=400, align="start", ink="#163047"):
        """Use set baselines and conservative text bounds in the face labels."""
        svg.append(f'<text x="{x}" y="{y}" text-anchor="{align}" font-size="{size}" '
                   f'font-weight="{weight}" style="fill:{ink}">{escape(text)}</text>')

    label(32, 54, "同样的笔数与面数，两种环带结构", 38, 700)
    label(630, 54, "Two maps with different belt structures", 29, 400, ink="#517086")
    label(32, 100, "每张图 36 笔，15 面，37 对真实共边。底色只标示环带，S 编号标示面。", 25)
    label(1048, 100, "36 strokes, 15 faces, 37 contacts. Tints mark belts only.", 25)
    for j, case_id in enumerate((36, 73)):
        case = data["cases"][case_id]
        family = case["family"]
        require(case["strokes"] == 36 and case["id"] == case_id, "wrong case")
        rows = case["adapted"]["atomic_edge_provenance"]
        roles = data["identities"][family]["mapping"]
        strokes = plan["families"][family]["drawing"]["strokes"]
        require(case["adapted"]["drawing"] == plan["families"][family]["drawing"], "drawing drift")
        svg.append(f'<g transform="translate({32+936*j},226)">')
        title = ("六边形双环带   /   Hexagonal double belt", "菱形三环带   /   Diamond triple belt")[j]
        label(0, -57, title, 29, 700)
        label(0, -18, "S0 = 1    框外面 / Exterior", 21, 500)
        svg.append('<g stroke="#203e53" stroke-width="2.8" stroke-linejoin="round">')
        svg.append(f'<rect width="900" height="600" fill="{FILL["r"]}"/>')
        centers = []
        incidence = CounterPairs()
        for name, face in roles.items():
            if name == "p_r":
                continue
            found = [k for k in range(36) if face in shore_pair(rows, k)]
            incidence.add(found)
            if name == "r":
                continue
            points = polygon([(tuple(strokes[k]["a"]), tuple(strokes[k]["b"])) for k in found])
            x, y = anchor(points)
            centers.append((x, y, face))
            points_s = " ".join(f"{a},{b}" for a, b in points)
            svg.append(f'<polygon points="{points_s}" fill="{FILL[name[0]]}">'
                       f'<title>{escape(name)} · {escape(face)}</title></polygon>')
        require(len(centers) == 13 and incidence.complete(), "missing boundary")
        svg.append("</g>")
        label(24, 39, "S1 = 2", 24, 700)
        for x, y, face in centers:
            label(x, y+7, face, 22, 700, "middle")
        for k, name in enumerate("UV" if j == 0 else "UVW"):
            ids = [roles[f"{name}{i}"] for i in range(6 if j == 0 else 4)]
            svg.append(f'<rect x="0" y="{625+37*k}" width="24" height="24" fill="{FILL[name]}"/>')
            label(37, 645+37*k, f"{name}       "+"    ".join(ids), 23)
        label(600, 645, "h = S14    中心 / Hub", 23, 500)
        label(600, 682, family, 22, 400, ink="#517086")
        svg.append("</g>")
    svg.append("</svg>")
    doc = "\n".join(svg)+"\n"
    root = ElementTree.fromstring(doc)
    require(len(root.findall(".//{http://www.w3.org/2000/svg}polygon")) == 26, "missing polygons")
    return doc


class CounterPairs:
    """Check each primal stroke was counted for exactly two incident regions."""

    def __init__(self):
        """Use an array indexed by the source stroke."""
        self.incidence = [0]*36

    def add(self, indices):
        """Count this face at every stroke on its boundary."""
        for k in indices:
            self.incidence[k] += 1

    def complete(self):
        """All 36 final strokes are genuine two-sided separators."""
        return self.incidence == [2]*36


def main():
    """Save a fresh SVG or compare it with a previous rendering."""
    p = ArgumentParser(description=__doc__)
    p.add_argument("--stem", type=Path, default=DEFAULT)
    p.add_argument("--output", type=Path, default=FIGURE)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    buf = render(args.stem).encode("utf-8")
    if args.check:
        require(args.output.read_bytes() == buf, "SVG mismatch")
    else:
        with args.output.open("xb") as f:
            f.write(buf)
    print(reference(args.output))


if __name__ == "__main__":
    main()
