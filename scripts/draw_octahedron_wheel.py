"""Draw the residual octahedral wheel and two checked four-color examples.

Only the five unpinned core vertices are drawn. The six private leaves are
omitted, and p_h is fixed only in the separate control at the bottom.
"""

from pathlib import Path
from xml.etree import ElementTree as ET


ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "docs/figures/octahedron-wheel-2026-12-23.svg"
PALETTE = {1: "#08695d", 2: "#265c9d", 3: "#a74619", 4: "#734495"}
RIM = "abcd"
LINKS = ("ab", "bc", "cd", "da", "ah", "bh", "ch", "dh")


def wheel(cx, names, title, note, summary, formula):
    """Place a proper wheel coloring and keep numbers readable without color."""
    colors = dict(zip("abcdh", names))
    if (len(names) != 5 or any(colors[a] == colors[b] for a, b in LINKS)
            or any(colors[v] == 2 for v in RIM)):
        raise ValueError("example violates an edge or the removed apex pin")
    points = {"a": (0, -129), "b": (129, 0), "c": (0, 129),
              "d": (-129, 0), "h": (0, 0)}
    out = [f'<g transform="translate({cx} 383)">',
           '<rect x="-293" y="-258" width="586" height="530" rx="16" fill="#f3f7f9"/>',
           f'<text y="-215" class="heading">{title}</text>',
           f'<text y="-187" class="note">{note}</text>']
    # A single set of coordinates is used in both panels. The rim and four
    # spokes are exactly the eight remaining adjacencies, with no diagonals.
    for a, b in LINKS:
        x, y = points[a]
        u, v = points[b]
        out.append(f'<line x1="{x}" y1="{y}" x2="{u}" y2="{v}" stroke="#6c8697" stroke-width="3"/>')
    for name, (x, y) in points.items():
        color = colors[name]
        if name == "h":
            out.extend((f'<circle r="41" fill="{PALETTE[color]}"/>',
                        f'<text y="8" class="hub">h = {color}</text>'))
        else:
            out.extend((f'<circle cx="{x}" cy="{y}" r="27" fill="{PALETTE[color]}"/>',
                        f'<text x="{x}" y="{y+9}" class="value">{color}</text>'))
            # Letter labels sit outside the four colored disks.
            lx, ly = {"a": (0, -164), "b": (178, 8),
                      "c": (0, 180), "d": (-178, 8)}[name]
            out.append(f'<text x="{lx}" y="{ly}" class="name">{name}</text>')
    out.extend((f'<text y="218" class="summary">{summary}</text>',
                f'<text y="249" class="formula">{formula}</text>', '</g>'))
    return "\n".join(out)


def render():
    """Separate the two free-leaf examples from the extra pinned-leaf control."""
    head = '''<svg xmlns="http://www.w3.org/2000/svg" width="1280" height="844"
 viewBox="0 0 1280 844" role="img" aria-labelledby="title desc">
<title id="title">八面体核心的剩余轮图 · Residual wheel of the octahedron</title>
<desc id="desc">With r pinned to 2 and only p_r pinned among the leaves, h can
match r or differ from it. Pinning p_h to 2 removes the first case. Then the
rim alternates two colors, so the pair a=3, c=4 has no extension.</desc>
<style>
text { font-family: Arial, "Microsoft YaHei", "PingFang SC", "Noto Sans CJK SC", sans-serif;
       text-anchor: middle; fill: #142f41 }
.heading { font-size: 26px; font-weight: 700 }
.note { font-size: 17px; fill: #496578 }
.name { font: italic 24px Georgia, serif }
.value { font-size: 26px; font-weight: 700; fill: white }
.hub { font-size: 21px; font-weight: 700; fill: white }
.summary { font-size: 22px; font-weight: 600 }
.formula { font-size: 20px; fill: #294c62 }
.left { text-anchor: start }
</style>
<rect width="1280" height="844" fill="#fff"/>
<text x="36" y="47" class="left" font-size="32" font-weight="700">八面体核心的剩余轮图</text>
<text x="387" y="46" class="left" font-size="22">Residual wheel of the octahedron</text>
<text x="36" y="94" class="left" font-size="20">固定 r = 2、p<tspan dy="4" font-size="15">r</tspan><tspan dy="-4"> = 1 后移去 r。两例均未固定其他私有叶，图中省略所有叶。</tspan></text>'''
    legend = []
    for value, hue in PALETTE.items():
        x = 1050 + 56*(value-1)
        legend.extend((f'<circle cx="{x}" cy="42" r="18" fill="{hue}"/>',
                       f'<text x="{x}" y="49" class="hub">{value}</text>'))
    a = wheel(329, (3, 1, 4, 1, 2), "轮心 h 与 r 同色", "Same apex color",
              "轮缘可用三色，对角两点可以异色", "a = 3,   c = 4")
    b = wheel(951, (3, 4, 3, 4, 1), "轮心 h 与 r 异色", "Different apex colors",
              "轮缘只能交替用两色，对角两点必须同色", "a = c = 3,   b = d = 4")
    tail = '''<rect x="36" y="678" width="1208" height="138" rx="16" fill="#fef4e9"/>
<text x="66" y="717" class="left" font-size="23" font-weight="700">再固定 p<tspan dy="5" font-size="16">h</tspan><tspan dy="-5"> = 2，便排除左图的情形</tspan></text>
<text x="66" y="755" class="left" font-size="19">此时 h ≠ 2，普通路径一致性仍保留 a = 3 与 c = 4 的组合。</text>
<text x="66" y="790" class="left note">With the extra leaf pin, ordinary path consistency still admits this unsupported pair.</text>
<path d="M778 702v90" stroke="#dfc6af" stroke-width="2"/>
<text x="1010" y="739" font-size="26" font-weight="700" style="fill:#953713">a = 3, c = 4　不可延拓</text>
<text x="1010" y="778" class="note">No extension since a = c is forced</text>
</svg>'''
    return "\n".join([head, *legend, a, b, tail]) + "\n"


def main():
    """Check the SVG and permit only first creation or an exact readback."""
    svg = render()
    if len(ET.fromstring(svg).findall(".//{http://www.w3.org/2000/svg}line")) != 16:
        raise ValueError("expected eight edges in each wheel")
    if not OUTPUT.exists():
        with OUTPUT.open("x", encoding="utf-8", newline="\n") as out:
            out.write(svg)
    if OUTPUT.read_bytes() != svg.encode("utf-8"):
        raise ValueError("existing figure is different")
    print("Verified both examples and all 16 diagram edges.")


if __name__ == "__main__":
    main()
