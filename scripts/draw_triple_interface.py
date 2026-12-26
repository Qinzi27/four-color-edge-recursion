"""Draw three distinct pair witnesses and an eight-cycle interface example.

All solid segments denote true dual adjacency. The lower dashed lines belong
to a separate logical diagram. The fixed apex r is omitted from every wheel.
No geometric reachability or full planar gluing is asserted by the drawing.
"""

from html import escape
from math import cos, pi, sin
from pathlib import Path
from xml.etree import ElementTree as ET


ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "docs/figures/triple-interface-2026-12-23.svg"
INK, NOTE, HOT = "#132f42", "#465f72", "#a13225"
PALETTE = {1: "#08695d", 2: "#265c9d", 3: "#a74619", 4: "#734495"}
SVG = "http://www.w3.org/2000/svg"


def label(x, y, text, size=20, *, hue=INK, weight=400, start=False):
    """Keep all explanatory text selectable, with an explicit baseline."""
    anchor = "start" if start else "middle"
    return (f'<text x="{x}" y="{y}" text-anchor="{anchor}" fill="{hue}" '
            f'font-size="{size}" font-weight="{weight}">{escape(text)}</text>')


def box(x, y, width, height, color):
    """Separate examples with a light rectangular background."""
    return f'<rect x="{x}" y="{y}" width="{width}" height="{height}" rx="18" fill="{color}"/>'


def disk(x, y, value, *, selected=False, hub=False):
    """Use a numeric color code, an optional focus ring, or a blocked cross."""
    radius = 32 if hub else 21
    out = []
    if selected:
        out.append(f'<circle cx="{x}" cy="{y}" r="{radius+5}" fill="white" '
                   f'stroke="{INK}" stroke-width="2.5"/>')
    if value is None:
        out.append(f'<circle cx="{x}" cy="{y}" r="21" fill="#fff" stroke="{HOT}" stroke-width="2"/>')
        out.append(f'<path d="M{x-8} {y-8}l16 16m0 -16l-16 16" stroke="{HOT}" '
                   'stroke-width="3.5" stroke-linecap="round"/>')
    else:
        out.append(f'<circle cx="{x}" cy="{y}" r="{radius}" fill="{PALETTE[value]}"/>')
        out.append(label(x, y+7, f"h={value}" if hub else str(value), 20 if hub else 22,
                         hue="white", weight=700))
    return "\n".join(out)


def wheel(cx, cy, radius, vertices, rim, hub, selected):
    """Draw a wheel and check all numbered vertices or the explicit obstruction."""
    n = len(vertices)
    if len(rim) != n or n not in (4, 8):
        raise ValueError("unexpected rim")
    coords = [(round(cx+radius*sin(i*2*pi/n)), round(cy-radius*cos(i*2*pi/n))) for i in range(n)]
    out = []
    for i, (x, y) in enumerate(coords):
        # Omitted r has color 2. Each crossed vertex is adjacent to all colors.
        neighbors = {hub, 2, rim[(i-1) % n], rim[(i+1) % n]}
        if (rim[i] is None and neighbors != set(PALETTE)) or (rim[i] is not None and rim[i] in neighbors):
            raise ValueError("invalid example")
        for u, v in ((cx, cy), coords[(i+1) % n]):
            out.append(f'<line x1="{x}" y1="{y}" x2="{u}" y2="{v}" '
                       'stroke="#79909f" stroke-width="2.7"/>')
    out.append(disk(cx, cy, hub, selected="h" in selected, hub=True))
    for i, (x, y) in enumerate(coords):
        name = vertices[i]
        offset = radius + (40 if n == 4 else 43)
        lx = round(cx+offset*sin(i*2*pi/n))
        ly = round(cy-offset*cos(i*2*pi/n))+7
        out.append(disk(x, y, rim[i], selected=name in selected))
        out.append(label(lx, ly, name, 20, hue=INK if name in selected else NOTE,
                         weight=700 if name in selected else 400))
    return "\n".join(out)


def four_panels():
    """Display a different full coloring for each requested pair of the bad triple."""
    requested = {"h": 1, "a": 3, "c": 4}
    examples = [
        ("ha", (3, 4, 3, 4), 1, "可补 c = 3", "Completion with c = 3"),
        ("hc", (4, 3, 4, 3), 1, "可补 a = 4", "Completion with a = 4"),
        ("ac", (3, 1, 4, 1), 2, "可补 h = 2", "Completion with h = 2"),
        ("hac", (3, None, 4, None), 1, "b、d 均无色可用", "No color left for b or d"),
    ]
    out = []
    for ix, (selected, rim, hub, summary, caption) in enumerate(examples):
        values = dict(zip("abcd", rim), h=hub)
        if {x for x in requested if values[x] == requested[x]} != set(selected):
            raise ValueError("highlighted constraints disagree")
        cx = 188+328*ix
        blocked = ix == 3
        title = "   ".join(f"{x} = {requested[x]}" for x in selected)
        out.extend((box(cx-156, 131, 312, 399, "#fff1eb" if blocked else "#eff5f8"),
                    label(cx, 172, title, 23, hue=HOT if blocked else INK, weight=700),
                    wheel(cx, 314, 85, "abcd", rim, hub, selected),
                    label(cx, 483, summary, 22, hue=HOT if blocked else INK, weight=700),
                    label(cx, 511, caption, 17, hue=NOTE)))
    return "\n".join(out)


def parity_chain():
    """Show how scopes containing h link four isolated selected rim vertices."""
    names = ("x₁", "x₂", "x₃", "x₄", "x₅", "x₆", "x₇", "x₈")
    odd = names[::2]
    out = [box(32, 650, 1296, 486, "#f3f7f9"),
           label(296, 694, "八边轮图的真实邻接", 23, weight=700),
           label(296, 723, "Solid segments are true dual edges", 17, hue=NOTE),
           wheel(296, 925, 141, names, (3, 4)*4, 1, ("h", *odd)),
           '<path d="M546 684v415" stroke="#c9d7de" stroke-width="2"/>',
           label(594, 697, "接口保留 h 与四个奇数位置", 24, start=True, weight=700),
           label(594, 730, "The interface keeps h and four isolated rim positions.", 18,
                 start=True, hue=NOTE),
           label(594, 780, "当 h ≠ 2 时，轮缘两色交替。这四点必须同色。", 21, start=True),
           label(594, 812, "For h ≠ 2, alternating colors force equal values at odd positions.",
                 18, start=True, hue=NOTE)]
    # These dashes encode conditional equalities in a separate diagram.
    # Only the original eight-cycle has real dual edges between rim vertices.
    for index in range(3):
        start = 674 + index*184
        out.append(f'<path d="M{start} 894h124" fill="none" stroke="#236b73" '
                   'stroke-width="3" stroke-dasharray="7 6"/>')
        out.append(label(start+62, 878, "=", 24, hue="#236b73", weight=700))
        out.append(label(start+62, 963, f"(h, {odd[index]}, {odd[index+1]})", 20, weight=700))
    for index, name in enumerate(odd):
        x = 644 + index*184
        out.extend((label(x, 856, name, 22, weight=700), disk(x, 894, 3, selected=True)))
    out.extend((label(594, 1018, "四个分量，三条含 h 的三元约束", 23, weight=700, start=True),
                label(594, 1056, "虚线只表示条件等色，没有增加真实共边。", 20, start=True),
                label(594, 1089, "Dashed links denote conditional equalities only.", 18,
                      hue=NOTE, start=True)))
    return "\n".join(out)


def render():
    """Build one bilingual document with checked examples and no external assets."""
    return "\n".join([
        f'<svg xmlns="{SVG}" width="1360" height="1168" viewBox="0 0 1360 1168" '
        'role="img" aria-labelledby="title desc">',
        '<title id="title">三点接口的联合约束 · Joint constraints on three terminals</title>',
        '<desc id="desc">Three colorings realize three pairs separately, yet h=1, a=3, c=4 '
        'cannot hold together. An eight-cycle shows three logical links for four odd positions.</desc>',
        '<style>text{font-family:Arial,"Microsoft YaHei","PingFang SC","Noto Sans CJK SC",sans-serif}</style>',
        '<rect width="1360" height="1168" fill="white"/>',
        label(33, 53, "三个颜色对各有解，合在一起却无解", 32, weight=700, start=True),
        label(632, 52, "Pairwise support does not guarantee a joint extension", 23,
              hue=NOTE, start=True),
        label(34, 100, "外极 r = 2 已省略。深色外圈标出接口指定的取值。", 20, start=True),
        label(594, 100, "The fixed apex r = 2 is omitted. Outlined disks mark prescribed values.",
              18, hue=NOTE, start=True),
        four_panels(),
        label(34, 584, "如何保留关键的三元关系", 30, weight=700, start=True),
        label(441, 583, "How the ternary constraints work", 23, start=True, hue=NOTE),
        label(34, 624, "下图展示 h = 1 的一种合法配色。", 20, start=True),
        label(414, 624, "A valid example with h = 1 is shown below.", 18, start=True, hue=NOTE),
        parity_chain(), '</svg>', ''])


def main():
    """Refuse to overwrite a different figure and verify deterministic SVG bytes."""
    content = render().encode("utf-8")
    doc = ET.fromstring(content)
    if len(doc.findall(f".//{{{SVG}}}line")) != 4*8 + 16:
        raise ValueError("wheel edge count")
    if not OUTPUT.exists():
        with OUTPUT.open("xb") as file:
            file.write(content)
    if OUTPUT.read_bytes() != content:
        raise ValueError("existing image differs")
    print("Checked pair witnesses, blocked colors, 48 dual edges and exact SVG readback.")


if __name__ == "__main__":
    main()
