"""Render three archived plane maps and the first excess-pair table as standalone SVG."""

from gzip import decompress
from hashlib import sha256
from html import escape
from json import loads
from pathlib import Path
from xml.etree import ElementTree

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "docs/figures/coverage-pockets-2026-12-23.svg"
INK, MUTED, GREEN, AMBER = "#142f46", "#455f73", "#086e65", "#954108"


def archive(name, digest):
    """Bind the picture to a particular input archive and offline results."""
    raw = (ROOT / "outputs" / ("coverage-drawing-2026-12-23." + name)).read_bytes()
    if sha256(raw).hexdigest() != digest:
        raise ValueError(f"Unexpected {name} digest")
    return loads(decompress(raw) if name.endswith(".gz") else raw)


def label(x, y, value, size=21, color=INK, weight=400, anchor="start"):
    """Place escaped text by its baseline, leaving CJK fonts to the viewer."""
    return (f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" '
            f'font-weight="{weight}" text-anchor="{anchor}">{escape(value)}</text>')


def drawing(case, left, top):
    """Fill each actual dart boundary, then stroke only the nonvirtual primal segments."""
    geo = case["adapted"]["geometry"]
    edges, points, sides = geo["edges"], geo["vertices"], geo["faceOfDart"]
    prefix = case["id"] == 30
    coords = {1: (78, 312, "r = 2"), 2: (450, 123, "S2" if prefix else "a"),
              3: (664, 312, "S3" if prefix else "b"), 4: (450, 482, "c"),
              5: (240, 312, "d"), 6: (450, 312, "h"), 7: (580, 200, "x")}
    if case["family"] == "pockets":
        coords.update({7: (450, 186, "x"), 8: (596, 309, "y")})
    if prefix:
        coords.update({4: coords[6], 5: coords[7]})
    parts = [f'<g transform="translate({left} {top}) scale(.70)">',
             label(0, -13, "pᵣ = 1", 26, MUTED, 600)]
    for i, cycle in enumerate(geo["faces"]):
        if i == geo["outerFace"]:
            continue
        vertices = [points[edges[d // 2]["ab"[d % 2]]] for d in cycle]
        path = "M" + " L".join(f"{x},{y}" for x, y in vertices) + " Z"
        fill = {"r = 2": "#eef3f7", "h": "#bfe5de", "x": "#ffbf69",
                "y": "#ffbf69"}.get(coords[i][2], "#fafcfd")
        parts.append(f'<path d="{path}" fill-rule="evenodd" fill="{fill}"/>')
    real = set()
    for i, edge in enumerate(edges):
        if edge["virtual"]:
            continue
        real.add(tuple(sorted(sides[2 * i:2 * i + 2])))
        x, y = points[edge["a"]]
        u, v = points[edge["b"]]
        parts.append(f'<path d="M{x},{y} L{u},{v}" stroke="{INK}" '
                     'stroke-width="3.4" stroke-linecap="round"/>')
    if sorted(real) != [tuple(pair) for pair in case["edges"]]:
        raise ValueError("Displayed contacts disagree with the archived simple dual")
    for i in range(1, len(geo["faces"])):
        x, y, name = coords[i]
        parts.append(label(x, y, name, 28 if name in ("x", "y", "r = 2") else 35,
                           INK, 700, "middle"))
    return "\n".join(parts + ["</g>"])


def table(phase):
    """Read the row-major bitsets from the frozen initial state and the exact screen."""
    a, b, kept, supported = phase["first_pair_gap"]
    if (a, b, kept, supported) != ("S4", "S5", 31710, 8914):
        raise ValueError("Unexpected first ordered pair table")
    items = [label(805, 910, "h  /  x", 19, MUTED, 600, "middle")]
    for i in range(4):
        items += [label(867 + 58*i, 910, str(i+1), 21, INK, 600, "middle"),
                  label(805, 959 + 58*i, str(i+1), 21, INK, 600, "middle")]
        for j in range(4):
            bit = 1 << (4*i + j)
            fill, color, symbol = (("#c2e8de", GREEN, "+") if supported & bit else
                                   ("#ffe0b9", AMBER, "×") if kept & bit else
                                   ("#eef2f5", MUTED, "–"))
            x, y = 840 + j*58, 923 + i*58
            border = f' stroke="{AMBER}" stroke-width="3"' if (i, j) == (0, 2) else ""
            items += [f'<rect x="{x}" y="{y}" width="54" height="54" rx="6" '
                      f'fill="{fill}"{border}/>', label(x+27, y+36, symbol, 28, color, 700, "middle")]
    return "\n".join(items)


def render():
    """Compose both final drawings and the earlier six-face prefix at equal scale."""
    source = archive("inputs.json.gz", "13b576e326e3bca494f5b7bd290b64d8d6562cfc619e9a06433d5e85266039c4")
    checks = archive("check.json", "afd3e20e3ca36ee75210c62161b2fbe63e1fa98ecfd3a7ebcf100fa00d3d7b94")
    parts = ['<svg xmlns="http://www.w3.org/2000/svg" width="1460" height="1410" '
             'viewBox="0 0 1460 1410" role="img" aria-labelledby="title desc">',
             '<title id="title">八面体核心与两种接口 / Two interfaces on an octahedral core</title>',
             '<desc id="desc">The 13th stroke in the truncation leaves two adjacent faces '
             'forced to color 4 if h is 1 and x is 3. Six of twelve retained pairs fail.</desc>',
             '<rect width="1460" height="1410" fill="white"/>',
             '<g font-family="Arial, Microsoft YaHei, PingFang SC, sans-serif">',
             label(60, 59, "八面体核心的两种接口", 37, INK, 700),
             label(485, 57, "Two interfaces on an octahedral core", 27, MUTED),
             label(60, 102, "底色标记面的位置，黑线表示原图实边。两图都固定外面 pᵣ = 1 和框内面 r = 2。", 21),
             label(957, 102, "Shading identifies faces, not colors.", 20, MUTED),
             f'<path d="M60,126 H1400 M60,759 H1400" stroke="#cbd9e0" stroke-width="2"/>']
    for k, x, title, contacts, width in [
        (16, 60, "01   双口袋  /  Two pockets", "N(x) = {a, h}      N(y) = {b, h}",
         "补齐 {a, b, h} 后，外部树宽为 2。"),
        (32, 770, "02   截角  /  Truncation", "N(x) = {a, b, h}",
         "外部含完全图 K₄，当前分法的树宽为 3。"),
        (30, 60, "03   截角第 13 笔  /  First pair gap", "h = S4      x = S5      N(x) = {S2, S3, h}",
         "S3 仍连成一面，包含内框的左、下、右三侧。")]:
        case, checked = source["cases"][k], checks["cases"][k]
        y = 858 if k == 30 else 226
        solutions = checked["premises"][0]["solutions"]
        stats = f'{case["strokes"]} 笔  ·  {len(case["adapted"]["geometry"]["faces"])} 面  ·  '
        stats += f'{len(case["edges"])} 对共边面  ·  {solutions} 个锚定解'
        parts += [label(x, y-57, title, 26, INK, 700),
                  label(x+630, y-10, stats, 19, MUTED, 500, "end"), drawing(case, x, y),
                  label(x, y+463, contacts, 24, GREEN, 600), label(x, y+501, width)]
    parts += [label(770, 801, "04   有序颜色对  /  Ordered pairs (h, x)", 26, INK, 700),
              label(770, 848, "第 13 笔的初始关系表，行是 h，列是 x。", 21),
              table(checks["cases"][30]["phases"][0]),
              label(1107, 953, "+   可延拓  /  Supported   6", 20, GREEN, 600),
              label(1107, 1011, "×   多保留  /  Excess   6", 20, AMBER, 600),
              label(1107, 1069, "–   同色  /  Diagonal   4", 20, MUTED, 600),
              label(770, 1209, "为什么 (1, 3) 不可延拓？", 24, AMBER, 700),
              label(770, 1251, "S2、S3 都与 r、h、x 共边。若三者依次取 2、1、3，"),
              label(770, 1287, "S2、S3 就只能同取 4，违反二者之间的共边异色约束。"),
              label(770, 1333, "Both S2 and S3 would be forced to 4, yet they share an edge.", 20, MUTED),
              label(770, 1368, "因此，h 与 x 中必须恰有一个取 2。", 21, GREEN, 600), "</g></svg>"]
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    svg = render()
    ElementTree.fromstring(svg)
    if TARGET.exists():
        if TARGET.read_bytes() != svg.encode():
            raise FileExistsError("The existing figure differs from this rendering")
    else:
        with TARGET.open("x", encoding="utf-8", newline="\n") as file:
            file.write(svg)
