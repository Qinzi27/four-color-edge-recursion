"""Finite checks of two-terminal Ore inequalities. CPython 3.10+, stdlib."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import factorial
from pathlib import Path
from random import Random
from time import monotonic

SEED = 2718281828
HERE = Path(__file__).resolve().parent


def pack(data):
    """Deterministic encoding for input and case hashes."""
    return json.dumps(data, sort_keys=True, separators=(",", ":")).encode()


def edges(pairs):
    """Orient every simple edge towards the higher numbered endpoint."""
    raw = sorted(tuple(sorted(e)) for e in pairs)
    if len(set(raw)) != len(raw) or any(x == y for x, y in raw):
        raise ValueError("non-simple graph")
    return tuple(raw)


def order(g):
    """Graphs in the census have consecutive vertices and no isolates."""
    return max(max(e) for e in g) + 1


def cycle(n):
    """Cycle labelled in cyclic order."""
    return edges((i, (i+1) % n) for i in range(n))


def cone(g):
    """The new universal vertex is last."""
    n = order(g)
    return edges(g + tuple((i, n) for i in range(n)))


def ore(a, xy, b, z, part):
    """Only used to generate inputs. Retain A and renumber B minus z."""
    x, y = xy
    ns = {i for e in b if z in e for i in e if i != z}
    if xy not in a or not set() < set(part) < ns:
        raise ValueError("bad composition")
    ids = {u: i for i, u in enumerate(
        (v for v in range(order(b)) if v != z), start=order(a))}
    result = [e for e in a if e != xy]
    for e in b:
        if z in e:
            w = sum(e) - z
            result.append((x if w in part else y, ids[w]))
        else:
            result.append(tuple(ids[i] for i in e))
    return edges(result)


K4 = edges(combinations(range(4), 2))
K5 = edges(combinations(range(5), 2))
# In M the common vertices are 0,1. The second triangle is 4,5,6.
M = ore(K4, (0, 1), K4, 3, {0})
H1 = ore(ore(K4, (0, 1), M, 1, {2, 5}), (2, 3), M, 1, {2, 5})
# Tuples are graph name, graph, palette size, number of clique seeds or None.
EXACT = [('C3', cycle(3), 2, 1), ('C5', cycle(5), 2, 2),
         ('K4', K4, 3, 1), ('W5', cone(cycle(5)), 3, None), ('M', M, 3, 2)]
SAMPLED = [('MxM', ore(M, (0, 2), M, 1, {2, 5}), 3, 4),
           ('H1', H1, 3, 5), ('K5', K5, 4, 1), ('coneM', cone(M), 4, None),
           ('K5xK5', ore(K5, (0, 1), K5, 4, {0, 1}), 4, 2)]


def variants(g, prop):
    """Generate the full graph, every edge deletion or each unordered split."""
    n = order(g)
    if prop == 'R':
        yield g, ()
    elif prop == 'P':
        for e in g:
            yield tuple(f for f in g if f != e), e
    else:
        for x in range(n):
            inc = [e for e in g if x in e]
            # The first incident edge stays at x, fixing the clone symmetry.
            for mask in range(1, 1 << (len(inc)-1)):
                move = {e for i, e in enumerate(inc[1:]) if mask >> i & 1}
                yield edges((sum(e)-x, n) if e in move else e for e in g), (x, n)


def spanning(g):
    """Lexicographic Kruskal tree, with component representatives."""
    parent = list(range(order(g)))

    def find(i):
        while i != parent[i]:
            i = parent[i]
        return i

    tree, rest = [], []
    for u, v in g:
        a, b = find(u), find(v)
        if a == b:
            rest.append((u, v))
        else:
            tree.append((u, v))
            parent[b] = a
    if len(tree) != len(parent)-1:
        raise ValueError("disconnected input")
    return tree, rest


@lru_cache(None)
def perms(q):
    """Lexicographic permutation alphabet."""
    return tuple(permutations(range(q)))


def normalized(g, q, ends):
    """Use bits for all assignments satisfying the identity tree edges."""
    tree, chords = spanning(g)
    assignments = [z for z in product(range(q), repeat=order(g))
                   if all(z[x] != z[y] for x, y in tree)]
    common = (1 << len(assignments))-1
    parts = [common] if not ends else [0]*(q*q)
    if ends:
        x, y = ends
        for i, z in enumerate(assignments):
            parts[z[x]*q + z[y]] |= 1 << i
    masks = [[sum(1 << i for i, z in enumerate(assignments) if p[z[u]] != z[v])
              for p in perms(q)] for u, v in chords]
    for indices in product(range(len(perms(q))), repeat=len(chords)):
        active = common
        for mm, k in zip(masks, indices):
            active &= mm[k]
        yield indices, tuple((active & part).bit_count() for part in parts)


def normalized_by_labels(g, q, cover):
    """Propagate local names along edges. A partial edge rules out canonicity."""
    if any(-1 in p for p in cover):
        return False
    labels = {0: tuple(range(q))}
    changed = True
    while changed:
        changed = False
        for (x, y), p in zip(g, cover):
            if x in labels:
                other = tuple(p[a] for a in labels[x])
                if y in labels and other != labels[y]:
                    return False
                if y not in labels:
                    labels[y] = other
                    changed = True
            elif y in labels:
                labels[x] = tuple(p.index(a) for a in labels[y])
                changed = True
    if len(labels) != order(g):
        raise ValueError("not connected")
    return True


def independent_search(g, q, ends, cover):
    """Count from scratch by local domain deletion, branching on fixed ends first."""
    adj = [[] for _ in range(order(g))]
    for (x, y), p in zip(g, cover):
        inv = tuple(p.index(k) if k in p else -1 for k in range(q))
        adj[x].append((y, p))
        adj[y].append((x, inv))

    def visit(dom, fixed):
        if not dom:
            return 1
        x = fixed[0] if fixed else min(dom, key=lambda v: (dom[v].bit_count(), -len(adj[v])))
        colors = dom[x]
        total = 0
        while colors:
            low = colors & -colors
            colors -= low
            val = low.bit_length()-1
            rest = dom.copy()
            del rest[x]
            for y, p in adj[x]:
                if y in rest and p[val] >= 0:
                    rest[y] &= ~(1 << p[val])
                    if not rest[y]:
                        break
            else:
                total += visit(rest, fixed[1:])
        return total

    result = []
    for target in product(range(q), repeat=len(ends)):
        dom = dict.fromkeys(range(order(g)), (1 << q)-1)
        dom.update({x: 1 << v for x, v in zip(ends, target)})
        result.append(visit(dom, ends))
    return tuple(result)


@lru_cache(None)
def cuts(q):
    """All positive right-hand sides in the capacitated bipartite flow test."""
    sets = [[i for i in range(q) if b >> i & 1] for b in range(1, 1 << q)]
    return [(tuple(i*q+j for i in a for j in b), len(a)+len(b)-q)
            for a in sets for b in sets if len(a)+len(b) > q]


def check(prop, q, h, canonical, full, counts):
    """Use exact integers. Integer capacities imply supported perfect matchings."""
    t = factorial(q-1)**h if h else 1
    if prop == 'R':
        return counts[0] == 0 if canonical else counts[0] >= (2 if h and full else 1)*t
    if prop == 'P':
        return all(sum(counts[i] for i in idx) >= t*r for idx, r in cuts(q))
    d = [max(0, t-x) for x in counts]
    return all(sum(d[i*q:(i+1)*q]) <= t and sum(d[i::q]) <= t for i in range(q))


def trial(group, rng, deadline):
    """Run one graph in its declared mode and bind its ordered cases."""
    name, g, q, h = group
    result = dict(name=name, edges=g, vertices=list(range(order(g))), q=q, h=h)
    for prop in 'RPQ':
        digest, hist = sha256(), Counter()
        jobs = list(variants(g, prop))
        count = 0
        if rng is None:
            for graph, ends in jobs:
                digest.update(pack((graph, ends)))
                for idx, answers in normalized(graph, q, ends):
                    if not check(prop, q, h, not any(idx), True, answers):
                        raise ValueError((name, graph, ends, idx, answers))
                    digest.update(pack((idx, answers)))
                    count += 1
                    if prop == 'R':
                        hist[answers[0]] += 1
                if monotonic() > deadline:
                    raise TimeoutError(name)
        else:
            for run in range(-2 if prop == 'R' else 0, 24):
                graph, ends = jobs[0] if prop == 'R' else rng.choice(jobs)
                if run < 0:
                    cover = [perms(q)[0]]*len(graph)
                    if run == -1:
                        cover[0] = (-1,) + cover[0][1:]
                else:
                    cover = [rng.choice(perms(q)) for _ in graph]
                    if run % 2:
                        cover = [tuple(-1 if rng.random() < .25 else c for c in p) for p in cover]
                answers = independent_search(graph, q, ends, cover)
                full = all(-1 not in p for p in cover)
                canonical = prop == 'R' and normalized_by_labels(graph, q, cover)
                if not check(prop, q, h, canonical, full, answers):
                    raise ValueError((name, graph, ends, cover, answers))
                digest.update(pack((graph, ends, cover, answers)))
                count += 1
                if prop == 'R':
                    hist[answers[0]] += 1
                if monotonic() > deadline:
                    raise TimeoutError(name)
        result[prop] = dict(cases=count, variants_available=len(jobs), sha256=digest.hexdigest())
        if prop == 'R':
            result[prop]['histogram'] = dict(sorted(hist.items()))
    return result


def main():
    """Only write a success report after both phases and histogram comparison."""
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--out', type=Path)
    cli.add_argument('--crosscheck', type=Path, required=True)
    args = cli.parse_args()
    deadline = monotonic() + 300
    digest = lambda p: sha256(p.read_bytes()).hexdigest()
    hashes = {p.name: digest(p) for p in [Path(__file__), HERE/'crosscheck.py', HERE/'PLAN.md']}
    rng = Random(SEED)
    exact = [trial(item, None, deadline) for item in EXACT]
    sampled = [trial(item, rng, deadline) for item in SAMPLED]
    other = json.loads(args.crosscheck.read_bytes())
    if (other['source_sha256'] != hashes['crosscheck.py'] or other['status'] != 'complete'
            or not other['only_bad_is_identity'] or edges(other['input']['edges']) != M
            or {int(k): v for k, v in other['histogram'].items()} != exact[-1]['R']['histogram']):
        raise ValueError("M histogram or independent source mismatch")
    result = dict(status='complete', source_sha256=hashes, sample_seed=SEED,
                  inputs_sha256=sha256(pack((EXACT, SAMPLED, SEED))).hexdigest(),
                  independent_sha256=digest(args.crosscheck), M_histogram_match=True,
                  exact=exact, sampled=sampled, soft_seconds=300, workers=1)
    data = json.dumps(result, indent=2) + '\n'
    if monotonic() > deadline:
        raise TimeoutError("incomplete")
    if args.out:
        with args.out.open('x', encoding='utf-8') as f:
            f.write(data)
    else:
        print(data, end='')


if __name__ == '__main__':
    main()
