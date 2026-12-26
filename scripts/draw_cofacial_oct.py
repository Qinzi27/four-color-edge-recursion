"""Draw the 15-stroke cofacial test and its certified three-terminal conflict.

The printed map and the magnified junction share one copy of the exact
stroke list. The exterior legend, guide lines, hatching and labels do not
encode any geometric input or any new inequality.
"""

from gzip import decompress
from hashlib import sha256
from html import escape
import json
from pathlib import Path
from xml.etree import ElementTree as ET


ROOT = Path(__file__).resolve().parents[1]
CHECK = ROOT / "outputs/cofacial-star-2026-12-23.check.json"
OUTPUT = ROOT / "docs/figures/cofacial-octahedron-2026-12-23.svg"
SVG = "http://www.w3.org/2000/svg"
INK, NOTE, HOT = "#132f42", "#425e71", "#a13127"
PALETTE = {1: "#08695d", 2: "#265c9d", 3: "#a74619", 4: "#734495"}
A, B, C, D = (160, 70), (740, 70), (740, 530), (160, 530)
E, F, G, H = (320, 190), (580, 190), (580, 410), (320, 410)
U, V = (665, 200), (642, 297)
COLORS = {"p_r": 1, "r": 2, "h": 1, "a": 3, "p_b": 4}


def require(test, error):
    """Keep evidence and drawing checks active with optimized Python."""
    if not test:
        raise ValueError(error)


def cycle(*points):
    """Use directed strokes in their original order."""
    return list(zip(points, points[1:]+points[:1]))


def evidence():
    """Match the drawing, true contacts, point contacts, certificate and witnesses."""
    report = json.loads(CHECK.read_bytes())
    data = (ROOT / report["plan"]["path"]).read_bytes()
    require(report["status"] == "passed" and sha256(data).hexdigest() == report["plan"]["sha256"],
            "unverified drawing record")
    actual = json.loads(decompress(data))["families"]["oct"]["drawing"]
    expected = (cycle(A, B, C, D)+cycle(E, F, G, H)+[(A, E), (B, F), (C, G), (D, H)]
                +cycle(F, U, V))
    strokes = [(tuple(item["a"]), tuple(item["b"])) for item in actual["strokes"]]
    require(strokes == expected and actual["frame"] == {"width": 900, "height": 600},
            "geometry does not match the 15-stroke example")
    identity = report["identities"]["oct"]
    real = {frozenset(e) for e in identity["simple_edges"]}
    points = {frozenset(e) for e in identity["point_only"]}
    require(tuple(identity["vertex"]) == F and identity["dual_walk"] == ["h", "b", "p_b", "b", "a"],
            "different rotation at F")
    require(points == {frozenset(("h", "p_b")), frozenset(("a", "p_b"))}
            and len(real) == 14 and real.isdisjoint(points) and frozenset(("h", "a")) in real,
            "junction classification")
    case, = [c for c in report["cases"] if c["family"] == "oct" and c["control"] == "triple"]
    names = identity["mapping"]
    require(case["strokes"] == 15 and case["anchors"] == {names[k]: c for k, c in COLORS.items()}
            and case["verification"]["conclusive"] and case["dfs"]["status"] == "unsat",
            "wrong clamp")
    cert = case["dfs"]["certificate"]
    indexes = {case["sides"].index(side): name for name, side in names.items()}
    blockers = {indexes[item["neighbor"]]: item["color"] for item in cert["blockers"]}
    require(indexes[cert["vertex"]] == "b" and blockers == {"h": 1, "r": 2, "a": 3, "p_b": 4}
            and all(frozenset(("b", x)) in real for x in blockers), "uncertified blockers")
    triples = report["triples"]["oct"]
    require(triples["terminal_labels"] == ["h", "a", "p_b"] and triples["join_count"] == 36
            and triples["actual_count"] == 30 and len(triples["spurious"]) == 6, "triple census")
    bad, = [s for s in triples["spurious"] if s["triple"] == [1, 3, 4]]
    rows = []
    for pair, i in zip(triples["pair_order"], bad["pair_word_ids"]):
        word = triples["words"][i]
        color = {name: word[triples["sides"].index(side)] for name, side in names.items()}
        require(color["p_r"] == 1 and color["r"] == 2 and all(color[x] != color[y] for x, y in real),
                "invalid witness")
        require(all(color[triples["terminal_labels"][j]] == bad["triple"][j] for j in pair),
                "witness does not realize the stated pair")
        rows.append(tuple(color[x] for x in ("h", "a", "p_b", "b")))
    require(rows == [(1, 3, 1, 4), (1, 4, 4, 3), (2, 3, 4, 1)], "unexpected pair witness order")
    return strokes, rows


def text(x, y, value, size=20, *, color=INK, bold=False, left=False):
    """Emit bilingual labels and render the two leaf subscripts explicitly."""
    content = escape(value)
    for sub in ("r", "b"):
        content = content.replace("p_"+sub, f'p<tspan dy="5" font-size="{round(size*.75)}">{sub}</tspan>'
                                  '<tspan dy="-5">&#8203;</tspan>')
    return (f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" '
            f'font-weight="{700 if bold else 400}" text-anchor="{"start" if left else "middle"}">'
            f'{content}</text>')


def rect(x, y, width, height, fill, radius=16):
    """Create a rectangular face field or label panel."""
    return f'<rect x="{x}" y="{y}" width="{width}" height="{height}" rx="{radius}" fill="{fill}"/>'


def polygon(fill, *vertices):
    """Paint a polygon under the original linework without extra strokes."""
    points = " ".join(f"{x},{y}" for x, y in vertices)
    return f'<polygon points="{points}" fill="{fill}"/>'


def artwork(strokes):
    """Share the report's complete unscaled linework between map and inset."""
    items = ['<defs>', '<pattern id="hatch" width="12" height="12" patternUnits="userSpaceOnUse">',
             rect(0, 0, 12, 12, "#fff1e9", 0),
             '<path d="M-2 2L2 -2M0 12L12 0M10 14L14 10" stroke="#efc7b7" stroke-width="1.5"/>',
             '</pattern>', '<clipPath id="window"><rect x="1020" y="205" width="438" height="305" rx="12"/></clipPath>',
             '<g id="map">', rect(0, 0, 900, 600, "#e1edfb", 0), polygon("#f9fbfc", A, B, C, D),
             polygon("#ffe4cf", A, B, F, E), polygon("url(#hatch)", F, B, C, G),
             polygon("#d8f3e8", E, F, G, H), polygon(PALETTE[4], F, U, V),
             f'<rect width="900" height="600" fill="none" stroke="{INK}" stroke-width="3"/>']
    for (x, y), (u, v) in strokes:
        items.append(f'<line x1="{x}" y1="{y}" x2="{u}" y2="{v}" '
                     f'stroke="{INK}" stroke-width="2.7" stroke-linecap="round"/>')
    items.extend(['</g>', '</defs>'])
    return "\n".join(items)


def main_map():
    """The exposed pale green margin is the exterior face of the frame."""
    return "\n".join([rect(34, 132, 956, 696, "#dcf1e8"),
                      text(64, 170, "框外面 p_r = 1", 20, color=PALETTE[1], bold=True, left=True),
                      text(924, 170, "15 笔 · 8 面", 20, bold=True),
                      '<g transform="translate(62 198)">', '<use href="#map"/>',
                      text(450, 45, "r = 2", 27, color=PALETTE[2], bold=True),
                      text(450, 138, "a = 3", 29, color=PALETTE[3], bold=True),
                      text(450, 310, "h = 1", 32, color=PALETTE[1], bold=True),
                      text(237, 310, "d", 27, color=NOTE, bold=True),
                      text(450, 484, "c", 27, color=NOTE, bold=True),
                      rect(596, 326, 128, 60, "white", 9),
                      text(660, 351, "D(b) = ∅", 22, color=HOT, bold=True),
                      text(660, 375, "No color", 17, color=HOT),
                      text(630, 234, "4", 23, color="white", bold=True),
                      # Guide lines leave the real drawing unchanged.
                      '<path d="M656 224H772" stroke="white" stroke-width="6"/>',
                      '<path d="M656 224H772" stroke="#734495" stroke-width="2" stroke-dasharray="6 4"/>',
                      '<circle cx="656" cy="224" r="4" fill="white"/>',
                      text(826, 231, "p_b = 4", 23, color=PALETTE[4], bold=True),
                      '<path d="M548 224L580 190" stroke="#132f42" stroke-width="1.7" stroke-dasharray="5 3"/>',
                      '<circle cx="580" cy="190" r="6" fill="white" stroke="#132f42" stroke-width="3"/>',
                      text(535, 240, "F", 23, bold=True), '</g>'])


def detail():
    """Magnify the five sectors at F without inventing an edge at a point contact."""
    return "\n".join([rect(1004, 132, 470, 696, "#f2f6f9"),
                      text(1239, 177, "F 点局部放大  ·  Junction F", 24, bold=True),
                      '<g clip-path="url(#window)">',
                      '<use href="#map" transform="translate(1164 306) scale(1.7) translate(-580 -190)"/>',
                      '<path d="M1020 306H1164" stroke="#12698b" stroke-width="7"/>',
                      '<circle cx="1164" cy="306" r="7" fill="white" stroke="#132f42" stroke-width="3"/>',
                      text(1141, 338, "F", 21, bold=True),
                      text(1077, 418, "h = 1", 24, color=PALETTE[1], bold=True),
                      text(1091, 265, "a = 3", 24, color=PALETTE[3], bold=True),
                      text(1254, 374, "p_b", 22, color="white", bold=True),
                      text(1264, 405, "4", 22, color="white", bold=True),
                      text(1345, 279, "b", 24, color=HOT, bold=True),
                      text(1196, 464, "b", 24, color=HOT, bold=True), '</g>',
                      text(1239, 548, "绕 F 的对偶面边界走法", 21, bold=True),
                      text(1239, 586, "h → b → p_b → b → a → h", 23, bold=True),
                      text(1239, 619, "Both b sectors are the same face.", 18, color=NOTE),
                      '<path d="M1028 651H1450" stroke="#cad7df" stroke-width="2"/>',
                      '<path d="M1036 690H1079" stroke="#12698b" stroke-width="6"/>',
                      text(1100, 697, "h 与 a 共享一条真边", 20, bold=True, left=True),
                      text(1100, 723, "h and a share an edge.", 17, color=NOTE, left=True),
                      '<circle cx="1057" cy="763" r="7" fill="white" stroke="#132f42" stroke-width="3"/>',
                      text(1100, 770, "p_b 与 h、a 都只在 F 点相触", 20, bold=True, left=True),
                      text(1100, 799, "Point contact adds no inequality.", 17, color=NOTE, left=True)])


def summary(rows):
    """Extract witness colors for b from three different archived complete words."""
    labels = ("h = 1,  a = 3", "h = 1,  p_b = 4", "a = 3,  p_b = 4")
    out = [rect(34, 849, 956, 206, "#f2f6f9"),
           text(67, 892, "分开固定任意一对时，b 都能取得颜色", 24, bold=True, left=True),
           text(67, 923, "Three different complete colorings witness the three pairs.", 19, color=NOTE, left=True)]
    for index, (pair, row) in enumerate(zip(labels, rows)):
        x, color = 207+303*index, row[-1]
        out.extend((text(x, 970, pair, 21, bold=True),
                    text(x, 1017, f"b = {color}", 27, color=PALETTE[color], bold=True)))
    out.extend([rect(1004, 849, 470, 206, "#fff0e8"),
                text(1239, 892, "三点同时固定，b 无色可用", 24, color=HOT, bold=True),
                text(1239, 923, "Every color is blocked by a true neighbor.", 18, color=NOTE)])
    for i, (name, color) in enumerate((("h", 1), ("r", 2), ("a", 3), ("p_b", 4))):
        x = 1089+100*i
        out.extend((text(x, 966, name, 22, bold=True),
                    f'<circle cx="{x}" cy="1008" r="22" fill="{PALETTE[color]}"/>',
                    text(x, 1016, str(color), 22, color="white", bold=True)))
    return "\n".join(out)


def render():
    """Render the measured map and mark only the three additional test pins."""
    strokes, rows = evidence()
    return "\n".join([
        f'<svg xmlns="{SVG}" width="1508" height="1084" viewBox="0 0 1508 1084" role="img" aria-labelledby="title desc">',
        '<title id="title">八面体实图上的三点冲突 · A cofacial triple obstruction</title>',
        '<desc id="desc">With r fixed to 2, pinning h to 1, a to 3 and the triangular leaf to 4 '
        'blocks every color at b. Each pair of these three pins has a full extension.</desc>',
        '<style>text{font-family:Arial,"Microsoft YaHei","PingFang SC","Noto Sans CJK SC",sans-serif}</style>',
        rect(0, 0, 1508, 1084, "white", 0), artwork(strokes),
        text(35, 54, "八面体实图上的共面三点冲突", 33, bold=True, left=True),
        text(540, 53, "A cofacial triple obstruction on the octahedral map", 25, color=NOTE, left=True),
        text(35, 101, "双锚之外，另行固定 h = 1、a = 3、p_b = 4。白色面尚未赋值。", 21, left=True),
        text(746, 101, "The extra three pins form a separate test. White faces are unassigned.", 19,
             color=NOTE, left=True),
        main_map(), detail(), summary(rows), '</svg>', ''])


def main():
    """Validate SVG structure, then exclusively create or byte-check the figure."""
    content = render().encode("utf-8")
    root = ET.fromstring(content)
    require(len(root.findall(f".//{{{SVG}}}line")) == 15, "wrong source stroke count")
    require(len(root.findall(f".//{{{SVG}}}use")) == 2, "map and magnification must share one source")
    if not OUTPUT.exists():
        with OUTPUT.open("xb") as f:
            f.write(content)
    require(OUTPUT.read_bytes() == content, "existing figure differs")
    print("Checked inputs, 15 strokes, contact types, 3 pair witnesses, 4 blockers, XML and bytes.")


if __name__ == "__main__":
    main()
