"""Compile a tree of small bags from original face contacts, without coloring.

Split along real cliques of at most three free faces.  Each resulting piece
has its own allowance for temporary variables, not a shared global cutset.
Bags contain those variables explicitly. The effective separator width
inside a piece can therefore exceed three, and is reported as such.
"""

from itertools import combinations
from scripts.automatic_blocks import contacts, adjacency, components, require
from scripts.ternary_elimination import _search, _remove, _bits


class NoPlan(Exception):
    """Raised before any new choice if a budget or the structural family is exhausted."""


def compile_plan(raw, *, max_cut=2, state_limit=50000, subset_limit=4096,
                 cell_limit=2000000, split=True):
    """Return a certified bag layout or a nonverdict. Indices use raw side order."""
    data = contacts(raw)
    sides, anchors = data["sides"], data["anchors"]
    require(type(split) is bool and type(max_cut) is int and 0 <= max_cut <= 4
            and all(type(x) is int and x >= 0 for x in (cell_limit, subset_limit, state_limit)),
            "invalid compilation limits")
    idx = {x: i for i, x in enumerate(sides)}
    edges = [(idx[x], idx[y]) for x, y in data["edges"]]
    free = {i for i, x in enumerate(sides) if x not in anchors}
    g = adjacency(range(len(sides)), edges)
    bags, tree, pieces, seams = [], [], [], []
    info = {"status": "unknown", "states": 0, "subsets": 0, "cells": 0, "pieces": pieces,
            "bags": bags, "tree": tree, "seams": seams,
            "limits": dict(max_cut=max_cut, state_limit=state_limit, subset_limit=subset_limit,
                           cell_limit=cell_limit, split=split)}

    def insert(vertices):
        """Cap dense word space before any local tables are allocated."""
        info["cells"] += 4**len(vertices)
        if info["cells"] > cell_limit:
            raise NoPlan("cell-limit")
        bags.append(sorted(vertices))
        return len(bags)-1

    def piece(vertices):
        """Try increasing cutset cardinality. Only the structure enters this search."""
        for size in range(min(max_cut, len(vertices))+1):
            for cut in combinations(sorted(vertices), size):
                if info["subsets"] >= subset_limit:
                    raise NoPlan("subset-limit")
                info["subsets"] += 1
                remain = vertices-set(cut)
                graph = tuple(sum(1 << u for u in (g[v] & remain)) if v in remain else 0
                              for v in range(len(sides)))
                local = {"states": 0, "failed_masks": []}
                try:
                    order = _search(graph, sum(1 << i for i in remain), 3,
                                    state_limit-info["states"], local)
                except TimeoutError:
                    raise NoPlan("order-limit") from None
                finally:
                    info["states"] += local["states"]
                if order is None:
                    continue
                ids, links, later = [], {}, {}
                for v in order:
                    nb = list(_bits(graph[v]))
                    links[v] = insert([v, *nb, *cut])
                    ids.append(links[v])
                    later[v] = nb
                    graph = _remove(graph, v)
                if not ids:
                    ids.append(insert(cut))
                for v in order[:-1]:
                    tree.append([links[v], min((links[u] for u in later[v]), default=ids[-1])])
                pieces.append({"vertices": sorted(vertices), "cut": list(cut), "order": list(order),
                               "bag_ids": ids})
                return ids
        raise NoPlan("outside-local-cut-budget")

    def divide(vertices):
        """Each child contains the entire real clique. Join at bags covering it."""
        if split and len(vertices) > 1:
            for size in range(min(3, len(vertices)-2)+1):
                best = None
                for sep in combinations(sorted(vertices), size):
                    if not all(y in g[x] for x, y in combinations(sep, 2)):
                        continue
                    parts = list(components(g, vertices-set(sep)))
                    if len(parts) > 1:
                        score = max(len(p) for p in parts)
                        if best is None or score < best[0]:
                            best = (score, sep, parts)
                if best is None:
                    continue
                _, sep, parts = best
                ids, roots = [], []
                for part in parts:
                    child = divide(part | set(sep))
                    roots.append(next(j for j in child if set(sep) <= set(bags[j])))
                    ids.extend(child)
                for j in roots[1:]:
                    tree.append([roots[0], j])
                    seams.append({"edge": [roots[0], j], "scope": list(sep)})
                return ids
        return piece(vertices)

    try:
        divide(free)
    except (NoPlan, RecursionError, MemoryError) as exc:
        info["reason"] = str(exc) if isinstance(exc, NoPlan) else type(exc).__name__
        return info
    verify_layout(sides, anchors, edges, bags, tree)
    info.update(status="covered", max_bag=max(map(len, bags)),
                max_separator=max((len(set(bags[a]) & set(bags[b])) for a, b in tree), default=0))
    return info


def verify_layout(sides, anchors, edges, bags, tree):
    """Check the decomposition itself. Its safety does not rely on finding an optimal order."""
    free = {i for i, x in enumerate(sides) if x not in anchors}
    ids = set(range(len(bags)))
    require(bags and set().union(*map(set, bags)) == free and
            all(b == sorted(set(b)) for b in bags), "variable coverage")
    require(len(tree) == len(bags)-1 and all(x in ids and y in ids and x != y for x, y in tree),
            "tree size")
    links = adjacency(ids, tree)
    require(len(list(components(links, ids))) == 1, "disconnected bags")
    occur = {x: {i for i in ids if x in bags[i]} for x in free}
    require(all(len(list(components(links, s))) == 1 for s in occur.values()),
            "running intersection")
    require(all(occur[x] & occur[y] for x, y in edges if x in free and y in free),
            "missing true constraint")
