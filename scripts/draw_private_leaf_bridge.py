"""Plot the two recorded first choices at U without rerunning either solver.

Index and shard fingerprints are checked before parsing the measurements.
All drawn line segments are copied from the bound inputs in screen coordinates.
"""

from hashlib import sha256
from pathlib import Path
import gzip
import json
import xml.etree.ElementTree as ET


ROOT = Path(__file__).resolve().parents[1]
STEM = "outputs/private-leaf-bridge-2026-12-23."
INDEX = "a4cfb61738009adcfea181e545972fb679457e3661664826e9cef871bcf75317"
OUT = ROOT / "docs/figures/private-leaf-bridge-2026-12-23.svg"
NS = "{http://www.w3.org/2000/svg}"
U = [450, 60]


def require(truth, message):
    """A failed binding must prevent publication even with Python -O."""
    if not truth:
        raise ValueError(message)


def read(suffix, ref):
    """Check both the repository-relative name and the exact stored bytes."""
    name = STEM + suffix
    require(ref["path"] == name, "path mismatch")
    data = (ROOT / name).read_bytes()
    require(sha256(data).hexdigest() == ref["sha256"], name)
    return json.loads(gzip.decompress(data) if suffix.endswith(".gz") else data)


def evidence():
    """Bind the saved decisions to the corresponding original shots and shores."""
    index = read("index.json", {"path": STEM + "index.json", "sha256": INDEX})
    inputs = read("inputs.json", index["inputs"])
    plan = read("plan.json", inputs["plan"])
    cases = {}
    for key, size in (("A", 71), ("B", 72)):
        shard = read(key + ".json.gz", index["records"][key])
        require(shard["inputs"] == index["inputs"] and shard["key"] == key, "producer input")
        case = inputs["inputs"][key]
        adapted = case["adapted"]
        raw = plan["drawing"]
        require(adapted["drawing"] == dict(raw, strokes=raw["strokes"][:size]), "drawing")
        audit = case["geometry_audit"]
        require(audit["passed"] and audit["faces"] == 32 and audit["true_adjacencies"] == 42,
                "adjacency evidence")
        first = shard["result"]["first_step"]
        choice = first["selection"]
        side, value = first["literal"]
        candidates = choice["candidate_order"]
        name, = (n for n, s in case["mapping"].items() if s == side)
        require(first["kind"] == "commit" and first["commitments_before"] == {}
                and first["commitments_after"] == {side: value}
                and choice["side_id"] == side and value == candidates[0], "literal")
        edge, = (row for row in adapted["atomic_edge_provenance"]
                 if row["mother_id"] == choice["mother"])
        source, = edge["source_stroke_indices"]
        require(source == (35 if key == "A" else 71) and name == ("a1" if key == "A" else "p_a1"),
                "unexpected first mother")
        require(side in (edge["left_side"], edge["right_side"])
                and case["bridges"] == ([] if key == "A" else [edge])
                and (edge["left_side"] == edge["right_side"]) == (key == "B"), "shores")
        cases[key] = (adapted["drawing"]["strokes"], source, name, side, value, candidates)
    require(cases["B"][0][-1] == {"a": U, "b": [420, 73]}, "dangling segment")
    return cases


def math_label(name):
    """Use explicit subscripts for both core and private-leaf symbols."""
    return {"a1": 'a<tspan dy="4" font-size="14">1</tspan>',
            "p_a1": 'p<tspan dy="4" font-size="14">a1</tspan>'}[name]


def panel(key, case, offset):
    """Draw one 92 by 53 screen-pixel window at 6x, with y increasing downward."""
    strokes, selected, name, side, value, candidates = case
    title = "无悬边 / Without the bridge" if key == "A" else "加入悬边 / With the bridge"
    parts = [f'<g transform="translate({offset} 144)">',
             f'<text x="0" y="-52" font-size="21" font-weight="600">{key}　{title}</text>',
             f'<text x="552" y="-52" class="small" text-anchor="end">{len(strokes)} 划 / strokes</text>',
             '<rect width="552" height="318" fill="#f5f9fa"/>',
             '<path d="M0 318V0H552" stroke="#91a9b3" fill="none"/>',
             '<text x="547" y="-11" class="small" text-anchor="end">x →</text>',
             '<text x="-8" y="316" class="small" text-anchor="end">y ↓</text>']
    for x in (390, 420, 450):
        pos = 6*(x-375)
        parts.extend((f'<path d="M{pos} 0v-6" stroke="#91a9b3"/>',
                      f'<text x="{pos}" y="-11" class="small" text-anchor="middle">{x}</text>'))
    for y in (60, 73, 82, 92):
        pos = 6*(y-50)
        parts.extend((f'<path d="M0 {pos}h-6" stroke="#91a9b3"/>',
                      f'<text x="-9" y="{pos+5}" class="small" text-anchor="end">{y}</text>'))
    # Clip after translating the window, before applying the coordinate transform.
    # Retain all strokes in the SVG so the visible rays cannot be hand-adjusted.
    parts.append('<g clip-path="url(#window)"><g transform="scale(6) translate(-375 -50)">')
    for i, stroke in enumerate(strokes):
        (x, y), (u, v) = stroke["a"], stroke["b"]
        style = "selected" if i == selected else "leaf" if 35 <= i <= 37 else "wire"
        parts.append(f'<line id="{key}-{i}" x1="{x}" y1="{y}" x2="{u}" y2="{v}" class="{style}"/>')
    parts.append('</g></g>')
    if key == "B":
        parts.append('<circle cx="270" cy="138" r="5.5" fill="#16716d"/>')
    parts.extend(('<circle cx="450" cy="60" r="4.5" fill="#193b52"/>',
                  '<text x="450" y="42" class="point">U</text>',
                  f'<text x="45" y="245" class="symbol">{math_label("a1")}</text>',
                  f'<text x="133" y="207" class="symbol">{math_label("p_a1")}</text>',
                  '<text x="259" y="52" class="symbol">u<tspan dy="4" font-size="14">1</tspan></text>',
                  '<text x="312" y="248" class="symbol">y<tspan dy="4" font-size="14">1</tspan></text>',
                  '<text x="0" y="351" class="small">首个承诺 / First commit</text>',
                  '<text x="302" y="351" class="small">候选域 / Candidate set</text>',
                  f'<text x="0" y="383" font-size="23" font-weight="600">{math_label(name)}'
                  f'<tspan dy="-4"> = {value}　({side})</tspan></text>',
                  f'<text x="302" y="383" font-size="23">{{{", ".join(map(str, candidates))}}}</text>',
                  '</g>'))
    return "\n".join(parts)


def render(cases):
    """Build a bilingual figure. Color identifies stroke roles only."""
    head = '''<svg xmlns="http://www.w3.org/2000/svg" width="1230" height="633"
 viewBox="0 0 1230 633" role="img" aria-labelledby="title desc">
<title id="title">同一邻接图，不同的首选面 · Same adjacency graph, different first choices</title>
<desc id="desc">Both maps have 32 regions and 42 adjacent pairs. In B the new
dangling segment from U to (420,73) has the same leaf on both shores.</desc>
<defs><clipPath id="window"><rect width="552" height="318"/></clipPath></defs>
<style>
text { font-family: Arial, "Microsoft YaHei", "PingFang SC", "Noto Sans CJK SC", sans-serif; fill: #102d42 }
.small { fill: #435f70; font-size: 16px }
.point { font: italic 20px Georgia, serif; text-anchor: middle }
.symbol { font: 600 21px Arial, sans-serif; text-anchor: middle }
line { stroke-linecap: round }
.wire { stroke: #193b52; stroke-width: .36 }
.leaf { stroke: #bb4c09; stroke-width: .48 }
.selected { stroke: #16716d; stroke-width: .85 }
</style>
<rect width="1230" height="633" fill="#fff"/>
<text x="45" y="41" font-size="26" font-weight="700">同一邻接图，不同的首选面</text>
<text x="391" y="41" font-size="21">Same adjacency graph, different first choices</text>
<text x="1207" y="40" class="small" text-anchor="end">局部放大 / Detail ×6</text>'''
    tail = '''<path d="M45 548H1207" stroke="#c4d4d9"/>
<path d="M45 575h40" stroke="#16716d" stroke-width="5" stroke-linecap="round"/>
<text x="98" y="581" font-size="17">首选母线 / First selected line</text>
<text x="396" y="581" font-size="17">B 的悬边从 U 伸至 (420, 73)，两侧同属一个叶面。两图均为 32 面、42 对共边邻接。</text>
<text x="396" y="610" class="small">In B the bridge stays inside one leaf. Both maps have 32 regions and 42 adjacent pairs.</text>
</svg>'''
    return "\n".join([head, panel("A", cases["A"], 45), panel("B", cases["B"], 655), tail]) + "\n"


def main():
    """Check serialized coordinates, selected source IDs and byte-stable output."""
    cases = evidence()
    svg = render(cases)
    root = ET.fromstring(svg)
    for key, (strokes, selected, *_) in cases.items():
        for i, expected in enumerate(strokes):
            node = root.find(f".//{NS}line[@id='{key}-{i}']")
            actual = {"a": [int(node.get(k)) for k in ("x1", "y1")],
                      "b": [int(node.get(k)) for k in ("x2", "y2")]}
            require(actual == expected and (node.get("class") == "selected") == (i == selected),
                    "SVG stroke mismatch")
    if not OUT.exists():
        with OUT.open("x", encoding="utf-8", newline="\n") as stream:
            stream.write(svg)
    require(OUT.read_bytes() == svg.encode("utf-8"), "existing figure differs")
    print("Verified producer bindings, directed strokes and selected lines for A and B.")


if __name__ == "__main__":
    main()
