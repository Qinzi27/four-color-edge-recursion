"""Find anchored cycle bipyramids and certify their interfaces on a raw map.

This separate analysis path does not choose a face for the live solver.
Only real separators make edges. A filled pair means a bag requirement.
The structural search is independent of proposed colors and later commits.
"""

from itertools import combinations, product
from scripts.ternary_bag_join import join_bags
from scripts.three_port_transfer import ThreePortTransfer

K = (1, 2, 3, 4)


def require(ok, reason):
    """Validate input even in optimized Python."""
    if not ok:
        raise ValueError(reason)


def contacts(raw):
    """Parse the original geometry adapter's unpropagated contact document."""
    require({"sides", "lines"} <= set(raw) <=
            {"sides", "lines", "states", "anchors", "point_contacts"} and not raw.get("states"),
            "only original separator documents without derived states")
    sides = raw["sides"]
    require(isinstance(sides, list) and all(type(x) is str for x in sides)
            and len(set(sides)) == len(sides), "face identities")
    pins = raw.get("anchors", {})
    require(isinstance(pins, dict) and all(x in sides and type(c) is int and c in K
                                           for x, c in pins.items()), "anchor format")
    sources, ids, bridges = {}, set(), []
    for line in raw["lines"]:
        require(set(line) == {"id", "kind", "left", "right"} and line["id"] not in ids,
                "original line id or field")
        ids.add(line["id"])
        x, y = line["left"], line["right"]
        require(x in sides and y in sides and line["kind"] ==
                ("bridge" if x == y else "separator"), "inconsistent shores")
        if x == y:
            bridges.append(line["id"])
        else:
            sources.setdefault(tuple(sorted((x, y))), []).append(line["id"])
    return {"sides": list(sides), "anchors": dict(pins), "bridges": bridges,
            "edges": [list(e) for e in sorted(sources)],
            "line_ids": [sources[e] for e in sorted(sources)]}


def adjacency(sides, edges):
    """Construct a simple undirected graph on face identities."""
    g = {v: set() for v in sides}
    for u, v in edges:
        g[u].add(v)
        g[v].add(u)
    return g


def components(g, vertices):
    """Enumerate components of an induced subgraph in reproducible order."""
    unseen = set(vertices)
    while unseen:
        stack, comp = [min(unseen)], set()
        while stack:
            x = stack.pop()
            if x in unseen:
                unseen.remove(x)
                comp.add(x)
                stack.extend(g[x] & unseen)
        yield comp


def candidates(data):
    """Recognize common-neighbor cycles and absorb pendant tree components.

    On planar input a common-neighbor induced subgraph has degree at most
    two: a degree-three vertex there would give a K3,3 subgraph. A core
    must be induced. Absorption never traverses a second attachment.
    """
    g = adjacency(data["sides"], data["edges"])
    found = []
    for r in sorted(data["anchors"]):
        for h in sorted(set(g)-g[r]-{r}):
            for cycle in components(g, g[r] & g[h]):
                if len(cycle) < 3 or any(len(g[x] & cycle) != 2 for x in cycle):
                    continue
                rim = [min(cycle)]
                while len(rim) < len(cycle):
                    rim.append(min((g[rim[-1]] & cycle)-set(rim)))
                core, parent = cycle | {r, h}, {}
                for branch in components(g, set(g)-core):
                    incidence = [(x, y) for x in branch for y in g[x] & core]
                    if len(incidence) != 1 or sum(len(g[x] & branch) for x in branch) != 2*(len(branch)-1):
                        continue
                    child, root = incidence[0]
                    parent[child] = root
                    queue = [child]
                    for x in queue:
                        for y in sorted((g[x] & branch)-set(parent)):
                            parent[y] = x
                            queue.append(y)
                block = core | set(parent)
                contacts_at = sorted(x for x in block if g[x]-block)
                ports = [x for x in contacts_at if x not in data["anchors"]]
                found.append({"r": r, "h": h, "rim": rim, "parent": parent,
                              "vertices": sorted(block), "boundary": contacts_at, "ports": ports})
    return found


def two_bags(vertices, edges):
    """Eliminate a degree-at-most-two vertex, or return a minor obstruction.

    Filling a missing pair at degree two is equivalent to contracting one
    incident edge. The residual minimum-degree-three graph certifies failure.
    """
    g = adjacency(vertices, edges)
    bags, trace = [], []
    while g:
        x = min(g, key=lambda v: (len(g[v]), v))
        if len(g[x]) > 2:
            return {"status": "blocked", "steps": trace, "minor": {v: sorted(g[v]) for v in sorted(g)}}
        neighbors = sorted(g.pop(x))
        bags.append([x]+neighbors)
        trace.append([x, neighbors])
        for y in neighbors:
            g[y].discard(x)
            g[y].update(set(neighbors)-{y})
    pos = {b[0]: i for i, b in enumerate(bags)}
    tree = [[i, min((pos[x] for x in bag[1:]), default=len(bags)-1)]
            for i, bag in enumerate(bags[:-1])]
    return {"status": "covered", "bags": bags, "tree": tree}


def layout(data, blocks, selection):
    """Partition actual edges and build the exterior torso, with no new inequality."""
    role = {}
    keep = set(data["sides"])-set(data["anchors"])
    for j in selection:
        block = blocks[j]
        if role.keys() & set(block["vertices"]):
            return None
        role.update({v: j for v in block["vertices"]})
        keep.difference_update(block["vertices"])
        keep.update(block["ports"])
    owners, links = [], set()
    for x, y in data["edges"]:
        owner = role.get(x) if role.get(x) == role.get(y) else None
        owners.append(owner)
        if owner is None and x in keep and y in keep:
            links.add((x, y))
    marked = {pair for j in selection for pair in combinations(blocks[j]["ports"], 2)}
    torso = two_bags(keep, links | marked)
    return {"selected": list(selection), "edge_owner": owners, "exterior": sorted(keep),
            "external_edges": [list(e) for e in sorted(links)],
            "marks": [list(e) for e in sorted(marked)], "torso": torso}


def recognize(raw, limit=4096):
    """Try disjoint maximal-tree templates first, then the bare exterior.

    An exhausted search has meaning only for this declared template family.
    A budget cutoff is distinct from a proof of noncoverage.
    """
    require(type(limit) is int and limit >= 0, "selection limit")
    data = contacts(raw)
    blocks = candidates(data)
    eligible = [i for i, b in enumerate(blocks) if len(b["ports"]) <= 3]
    result = {"data": data, "blocks": blocks, "eligible": eligible, "attempts": 0,
              "limit": limit, "rejections": [], "status": "unknown", "layout": None}
    for size in range(len(eligible), -1, -1):
        for choice in combinations(eligible, size):
            if result["attempts"] >= limit:
                return result
            result["attempts"] += 1
            current = layout(data, blocks, choice)
            if current is None:
                result["rejections"].append({"selected": list(choice), "reason": "overlap"})
            elif current["torso"]["status"] == "blocked":
                result["rejections"].append({"selected": list(choice), "reason": "width",
                                              "torso": current["torso"]})
            else:
                result.update(status="covered", layout=current)
                return result
    result["status"] = "uncovered"
    return result


def compile_table(block, pins):
    """Recondition all affected local lists and project to the original live ports."""
    lists = {x: [pins[x]] if x in pins else list(K) for x in block["vertices"]}
    obj = ThreePortTransfer(r=block["r"], h=block["h"], rim=block["rim"],
                            t=pins[block["r"]], parent=block["parent"], lists=lists)
    scope = block["ports"]
    rows = [list(w) for w in product(K, repeat=len(scope)) if obj.accepts(dict(zip(scope, w)))]
    return {"scope": scope, "rows": rows, "lists": lists}


def evaluate(plan, extra=None, cache=None):
    """Join exact local tables and true exterior constraints for one hard premise.

    Reuse is keyed by the full block description and every pin in that
    block, including boundary pins. Never use passive domain reductions.
    """
    data, cut = plan["data"], plan["layout"]
    if plan["status"] != "covered":
        return {"status": plan["status"]}
    extra = {} if extra is None else extra
    require(all(x in data["sides"] and x not in data["anchors"] and type(c) is int and c in K
                for x, c in extra.items()), "invalid additional commitments")
    pins = {**data["anchors"], **extra}
    cache = {} if cache is None else cache
    domains = {x: [pins[x]] if x in pins else list(K) for x in cut["exterior"]}
    tables, changed, factors, impossible = [], [], [], []
    for j in cut["selected"]:
        block = plan["blocks"][j]
        key = (block["r"], block["h"], tuple(block["rim"]), tuple(sorted(block["parent"].items())),
               tuple(block["ports"]), tuple((v, pins.get(v)) for v in block["vertices"]))
        if key not in cache:
            cache[key] = compile_table(block, pins)
            changed.append(j)
        table = cache[key]
        tables.append(table)
        if table["scope"]:
            factors.append((table["scope"], table["rows"]))
        elif not table["rows"]:
            impossible.append(["block", j])
    for edge_id, ((x, y), owner) in enumerate(zip(data["edges"], cut["edge_owner"])):
        if owner is not None:
            continue
        if x in domains and y in domains:
            factors.append(([x, y], [(a, b) for a in K for b in K if a != b]))
        elif x in domains or y in domains:
            v, z = (x, y) if x in domains else (y, x)
            domains[v] = [a for a in domains[v] if a != pins[z]]
        elif pins[x] == pins[y]:
            impossible.append(["edge", edge_id])
    t = cut["torso"]
    outcome = (join_bags(domains, t["bags"], t["tree"], factors) if domains else
               {"rows": [], "messages": [], "witness": {}, "status": "sat", "owners": []})
    ok = not impossible and outcome["status"] == "sat"
    return {"status": "sat" if ok else "unsat", "tables": tables, "rebuilt": changed,
            "exterior_domains": domains, "constant_conflicts": impossible,
            "conditional_exterior": outcome}
