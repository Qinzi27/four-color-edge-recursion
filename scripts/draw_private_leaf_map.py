"""Render the fixed 71-stroke example as an annotated, uncolored SVG.

Run from the repository with Python 3.10+. The inset reuses original line
groups and enlarges them uniformly. No geometry engine or solver is run.
"""

from pathlib import Path
import sys
import xml.etree.ElementTree as ET


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.private_leaf_drawing import CENTERS, drawing


OUTPUT = ROOT / "docs/figures/private-leaf-frame-2026-12-23.svg"
NS = "{http://www.w3.org/2000/svg}"
MAIN = {"u1": (70, 48), "v1": (416, 252), "u2": (362, 318), "v2": (538, 318),
        "a1": (262, 133), "b1": (262, 163), "c1": (638, 133), "d1": (638, 163),
        "y1": (426, 146), "z1": (474, 146)}
DETAIL = {"a2": (423, 371), "b2": (477, 371), "c2": (423, 466),
          "d2": (477, 466), "y2": (427, 399), "z2": (427, 433)}


def label(name, x, y, scale):
    """Set one core label. Coordinates are in the original screen plane."""
    size = 19 / scale
    return (f'<text data-core="{name}" class="name" x="{x}" y="{y+size*.30:.3f}" '
            f'font-size="{size:.3f}">{name[0]}'
            f'<tspan dy="{size*.21:.3f}" font-size="{size*.68:.3f}">{name[1]}</tspan></text>')


def render():
    """Keep the frame, 71 source strokes, text, and enlarged excerpt distinct."""
    raw = drawing()
    parts = ['''<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink"
 width="1220" height="794" viewBox="0 0 1220 794" role="img" aria-labelledby="title desc">
<title id="title">私有叶的矩形地图 · Rectangular map with private leaves</title>
<desc id="desc">The exterior is p_u1. Only u1 touches the frame. Each of the other
15 core regions contains one small triangular leaf. The right inset enlarges the
second patch between O and T. Stroke styles identify geometry only.</desc>
<style>
text { font-family: Arial, "Microsoft YaHei", "PingFang SC", "Noto Sans CJK SC", sans-serif; fill: #102d42 }
.note { font-size: 16px; fill: #435f70 }
.name { font-family: Arial, sans-serif; font-weight: 600; text-anchor: middle }
.junction { font: italic 16px Georgia, serif; fill: #526b78; text-anchor: middle }
.wire { stroke: #193b52; stroke-width: 1.9; stroke-linecap: round }
.leaf { stroke: #bb4c09; stroke-width: 2.1; stroke-linecap: round }
</style>
<rect width="1220" height="794" fill="#fff"/>
<text x="28" y="43" font-size="26" font-weight="700">私有叶的矩形地图</text>
<text x="258" y="43" font-size="21">Rectangular map with private leaves</text>
<text x="1192" y="29" text-anchor="end" font-size="17" font-weight="600">71 条线段　32 个面　42 对共边邻接</text>
<text x="1192" y="52" text-anchor="end" class="note">71 strokes · 32 regions · 42 adjacent pairs</text>
<rect x="12" y="75" width="932" height="663" fill="#edf4f5"/>
<text x="34" y="105" font-size="17" data-leaf="p_u1">框外面 / Exterior　p<tspan dy="4" font-size="13">u1</tspan></text>
<g id="map" transform="translate(28 122)">
<rect id="frame" width="900" height="600" fill="#fff" stroke="#16716d" stroke-width="2.6"/>
<text x="94" y="54" class="note">包围面 / Enclosing region</text>''']

    def group(key, start, stop, kind, leaf=None):
        """Emit each stroke once, attaching semantic names to the 15 leaf groups."""
        extra = f' data-leaf="{leaf}"' if leaf else ""
        parts.append(f'<g id="{key}" class="{kind}"{extra}>')
        if leaf:
            parts.append(f'<title>{leaf}</title>')
        for i in range(start, stop):
            (x, y), (u, v) = (raw["strokes"][i][k] for k in ("a", "b"))
            parts.append(f'<line id="s{i}" x1="{x}" y1="{y}" x2="{u}" y2="{v}"/>')
        parts.append("</g>")

    group("link", 0, 4, "wire")
    group("first", 4, 15, "wire")
    group("second", 15, 26, "wire")
    for i, (name, _, _) in enumerate(CENTERS):
        if i == 9:
            parts.append('<g id="second-leaves">')
        group("leaf-" + name, 26 + 3*i, 29 + 3*i, "leaf", "p_" + name)
    parts.append("</g>")
    parts.extend(label(name, x, y, 1) for name, (x, y) in MAIN.items())
    parts.append('''<text class="junction" x="450" y="290">O</text>
<text class="junction" x="450" y="575">T</text>
</g>
<text x="1080" y="103" text-anchor="middle" font-size="19" font-weight="600">第二构件局部</text>
<text x="1080" y="128" text-anchor="middle" class="note">Second patch · 1.8×</text>
<text class="junction" x="1080" y="179">O</text>
<g transform="translate(1080 193) scale(1.8) translate(-450 -300)">
<use xlink:href="#second"/>
<use xlink:href="#second-leaves"/>''')
    parts.extend(label(name, x, y, 1.8) for name, (x, y) in DETAIL.items())
    parts.append('''</g>
<text class="junction" x="1080" y="668">T</text>
<text x="1080" y="705" class="note" text-anchor="middle">O、T 为线段交点</text>
<text x="1080" y="728" class="note" text-anchor="middle">O and T are junctions</text>
<text x="28" y="773" font-size="17">面 x 内的橙色小三角形围成私有叶 p<tspan dy="4" font-size="13">x</tspan></text>
<text x="350" y="773" class="note">Each small orange triangle in x encloses its private leaf p<tspan dy="4" font-size="12">x</tspan></text>
<text x="1192" y="773" class="note" text-anchor="end">未配色 / No coloring shown</text>
</svg>''')
    return "\n".join(parts) + "\n"


def check(source):
    """Verify all directed lines, the frame, labeled identities and inset links."""
    root = ET.fromstring(source)
    lines = root.findall(".//" + NS + "line")
    strokes = [{"a": [int(line.attrib[v]) for v in ("x1", "y1")],
                "b": [int(line.attrib[v]) for v in ("x2", "y2")]} for line in lines]
    frame = root.find(".//*[@id='frame']")
    raw = drawing()
    if (len(lines) != 71 or strokes != raw["strokes"] or frame is None
            or any(int(frame.get(k)) != v for k, v in raw["frame"].items())):
        raise ValueError("drawing mismatch")
    cores = [c+i for i in "12" for c in "uvabycdz"]
    for field, expected in (("data-core", cores), ("data-leaf", ["p_" + x for x in cores])):
        if sorted(e.get(field) for e in root.iter() if field in e.attrib) != sorted(expected):
            raise ValueError(field + " mismatch")
    links = [e.get("{http://www.w3.org/1999/xlink}href") for e in root.findall(NS + "g/" + NS + "use")]
    if links != ["#second", "#second-leaves"]:
        raise ValueError("inset mismatch")


if __name__ == "__main__":
    # A matching rerun is read-only. Never silently overwrite a different figure.
    svg = render()
    check(svg)
    if not OUTPUT.exists():
        with OUTPUT.open("x", encoding="utf-8", newline="\n") as stream:
            stream.write(svg)
    if OUTPUT.read_bytes() != svg.encode("utf-8"):
        raise ValueError("existing figure differs")
    print("Verified frame, 71 directed strokes, 16 core labels and 16 leaf identities.")
