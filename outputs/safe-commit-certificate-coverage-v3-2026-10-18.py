"""Classify saved decisions by sufficient extension certificates, offline only.

This post-development diagnostic never calls a coloring producer or an exact
solver. It freezes all 86 off-mode records before evaluating any criterion.
Color-permutation criteria assume the original state is extendible and its
saved domains retain every true solution. List peeling instead constructs and
checks a complete coloring directly from the original edges and commitments.
Failure of a criterion is not a counterexample to safe commitment.
"""

from argparse import ArgumentParser
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from itertools import combinations, product
import gzip
import json
from pathlib import Path
import time


ROOT = Path(__file__).resolve().parents[1]
BASE = 'quaternary-nogood-ablation-2026-10-18'
PALETTE = {1, 2, 3, 4}


def read(path):
    """Decode a local JSON artifact, including the frozen gzip records."""
    data = Path(path).read_bytes()
    return json.loads(gzip.decompress(data) if str(path).endswith('.gz') else data)


def digest(path):
    """Bind actual bytes, not normalized JSON representations."""
    return sha256(Path(path).read_bytes()).hexdigest()


def write_new(path, value):
    """Preserve all previous artifacts by refusing replacement."""
    with Path(path).open('x', encoding='utf-8') as handle:
        json.dump(value, handle, ensure_ascii=False, indent=2)
        handle.write('\n')


def graph(raw):
    """Use only true separator adjacency; face identity is never a color."""
    sides = raw['sides']
    assert len(sides) == len(set(sides))
    adj = {v: set() for v in sides}
    for line in raw['lines']:
        if line['kind'] == 'separator':
            a, b = line['left'], line['right']
            assert a != b
            adj[a].add(b)
            adj[b].add(a)
    return adj


def component(adj, start, allowed):
    """Return the explicitly allowed connected component, deterministically."""
    seen, todo = {start}, [start]
    while todo:
        for v in sorted(adj[todo.pop()] & allowed - seen):
            seen.add(v)
            todo.append(v)
    return seen


def valid(adj, colors, commitments):
    """Check a proposed witness directly, without any propagation routine."""
    return (set(colors) == set(adj)
            and all(c in PALETTE for c in colors.values())
            and all(colors[v] == c for v, c in commitments.items())
            and all(colors[v] != colors[w] for v in adj for w in adj[v]))


def actual_commitments(raw, additional):
    """Restore immutable input anchors before adding the actual event prefix.

    The saved prefix ledger deliberately excludes initialization anchors. They
    are mathematical premises nevertheless and must constrain every witness.
    """
    result = dict(raw.get('anchors', {}))
    for vertex, color in additional.items():
        assert vertex not in result or result[vertex] == color, 'anchor overwritten'
        result[vertex] = color
    return result


def classify(adj, domains, commitments, literal):
    """Evaluate three sufficient criteria and retain explicit failure cores."""
    v, color = literal
    assert v not in commitments and color in domains[v]
    assert set(domains) == set(adj) and all(domains[x] for x in adj)
    assert all(domains[x] == {c} for x, c in commitments.items())
    free = set(adj) - set(commitments)
    comp = component(adj, v, free)
    boundary = set().union(*(adj[x] for x in comp)) & set(commitments)
    boundary_colors = {commitments[x] for x in boundary}
    forced = domains[v] == {color}
    symmetry = forced or domains[v] <= PALETTE - boundary_colors
    swaps = []
    for other in sorted(domains[v] - {color}):
        allowed = {x for x in adj if domains[x] & {other, color}}
        reachable = component(adj, v, allowed)
        pins = reachable & set(commitments)
        swaps.append({'other_color': other, 'component': sorted(reachable),
                      'pinned_vertices': sorted(pins)})
    kempe = all(not row['pinned_vertices'] for row in swaps)
    trial = {**commitments, v: color}
    lists = {x: PALETTE - {trial[w] for w in adj[x] if w in trial}
             for x in adj if x not in trial}
    remaining, order = set(lists), []
    while remaining:
        eligible = sorted(x for x in remaining
                          if len(adj[x] & remaining) < len(lists[x]))
        if not eligible:
            break
        x = eligible[0]
        order.append({'vertex': x, 'list': sorted(lists[x]),
                      'remaining_neighbors': sorted(adj[x] & remaining)})
        remaining.remove(x)
    witness = None
    if not remaining:
        witness = dict(trial)
        for row in reversed(order):
            x = row['vertex']
            available = lists[x] - {witness[w] for w in adj[x] if w in witness}
            assert available
            witness[x] = min(available)
        assert valid(adj, witness, trial)
    return {'literal': list(literal), 'forced': forced,
            'boundary_symmetry': {'passed': symmetry, 'component': sorted(comp),
                                 'boundary': sorted(boundary),
                                 'boundary_colors': sorted(boundary_colors)},
            'candidate_kempe': {'passed': kempe, 'swaps': swaps},
            'list_peeling': {'passed': not remaining, 'order': order,
                             'core': [{'vertex': x, 'list': sorted(lists[x]),
                                       'neighbors': sorted(adj[x] & remaining)}
                                      for x in sorted(remaining)],
                             'complete_witness': witness},
            'certified_by_any': symmetry or kempe or not remaining}


def saved_events(result):
    """Read immediate predecessors, never archived future target colors."""
    first = result['first_step']
    if first and first['kind'] != 'terminal':
        yield 'first', first['parent']['domains'], first['commitments_before'], first
    current = result['chain']['initial_state']
    for event in result['chain']['events']:
        assert event['commitments_before'] == current['commitments']
        yield 'chain-' + str(event['index']), current['domains'], current['commitments'], event
        current = {**event['after'], 'commitments': event['commitments_after']}


def prepare(prefix):
    """Freeze exact old sources and the full declared off-mode census."""
    manifest = ROOT / 'outputs' / ('quaternary-nogood-ablation-manifest-2026-10-18.json.gz')
    frozen = read(manifest)['source_sha256']
    assert len(frozen) == 357
    assert all(digest(ROOT / p) == h for p, h in frozen.items())
    names = [Path(__file__).relative_to(ROOT).as_posix(),
             manifest.relative_to(ROOT).as_posix(),
             'outputs/quaternary-nogood-ablation-check-2026-10-18.json',
             'docs/SAFE_COMMIT_THEORY_DRAFT-2026-10-18.md']
    shards = [f'outputs/{BASE}.json.gz.producer/{i:03d}-off.json.gz' for i in range(86)]
    write_new(prefix.with_suffix('.protocol.json'), {
        'created_at_utc': datetime.now(timezone.utc).isoformat(),
        'sources': frozen, 'input_sha256': {p: digest(ROOT / p) for p in names + shards},
        'shards': shards, 'expected_commits': 504, 'expected_rejections': 0,
        'selection': 'all 86 saved off-mode records; no outcome filtering',
        'criteria': ['boundary color permutation or singleton',
                     'candidate-supergraph two-color component avoids actual pins',
                     'raw-neighbor lists with degree strictly smaller than list size'],
        'scope': 'post-development theorem coverage on existing paired regression paths',
        'exact_queries': 0, 'producer_calls': 0, 'random_seeds': [],
        'resources': {'maximum_cases': 86, 'maximum_events': 504,
                      'maximum_vertices': 11, 'selftest_vertices_at_most': 5,
                      'whole_soft_seconds': 120}})


def run(prefix):
    """Apply certificates after the input freeze, preserving uncovered events."""
    protocol = read(prefix.with_suffix('.protocol.json'))
    assert all(digest(ROOT / p) == h for p, h in protocol['sources'].items())
    assert all(digest(ROOT / p) == h for p, h in protocol['input_sha256'].items())
    checked = read(ROOT / 'outputs/quaternary-nogood-ablation-check-2026-10-18.json')
    assert checked['passed'] and checked['evidence_checked']
    rows, counts, started = [], Counter(), time.perf_counter()
    for shard in protocol['shards']:
        saved = read(ROOT / shard)
        assert saved['status'] == 'complete' and saved['mode'] == 'off'
        result = saved['result']
        raw = result['base']['scope']['original_input']
        adj = graph(raw)
        assert len(adj) <= 11
        for event_id, values, commitments, event in saved_events(result):
            counts[event['kind']] += 1
            if event['kind'] != 'commit':
                continue
            domains = {v: set(d) for v, d in zip(raw['sides'], values)}
            commitments = actual_commitments(raw, commitments)
            cert = classify(adj, domains, commitments, event['literal'])
            cert.update(case_id=saved['id'], event_id=event_id,
                        commitments=commitments, domains={v: sorted(d) for v, d in domains.items()})
            rows.append(cert)
            for name in ('boundary_symmetry', 'candidate_kempe', 'list_peeling'):
                counts[name] += cert[name]['passed']
            counts['certified_by_any'] += cert['certified_by_any']
            counts['uncovered'] += not cert['certified_by_any']
        assert time.perf_counter() - started < protocol['resources']['whole_soft_seconds']
    assert counts['commit'] == protocol['expected_commits'] and counts['reject'] == 0
    write_new(prefix.with_suffix('.json'), {
        'protocol_sha256': digest(prefix.with_suffix('.protocol.json')),
        'passed': True, 'cases': len(protocol['shards']), 'counts': dict(counts), 'rows': rows,
        'limitations': 'conditional symmetry criteria use prior SAT and sound domains; '
                       'peeling supplies checked actual witnesses; uncovered does not mean unsafe',
        'producer_calls': 0, 'exact_solver_calls': 0})
    print(json.dumps(dict(counts), ensure_ascii=False))


def selftest(prefix):
    """Check all simple graphs through four vertices plus all wheel pin prefixes.

    Literal assignment enumeration is confined to these declared fixtures; it
    never supplies a choice or result to the saved-path certificate analysis.
    """
    fixtures = []
    for n in range(1, 5):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            adj = {str(v): set() for v in range(n)}
            for i, (a, b) in enumerate(edges):
                if mask & (1 << i):
                    adj[str(a)].add(str(b)); adj[str(b)].add(str(a))
            fixtures.append(adj)
    wheel = {str(v): set() for v in range(5)}
    for a, b in [(0, 1), (1, 2), (2, 3), (3, 0)] + [(4, v) for v in range(4)]:
        wheel[str(a)].add(str(b)); wheel[str(b)].add(str(a))
    fixtures.append(wheel)
    # Replay a saved-style prefix whose ledger omits the original anchor.
    anchored = {'anchors': {'0': 1}}
    merged_pins = actual_commitments(anchored, {'1': 2})
    assert merged_pins == {'0': 1, '1': 2}
    edge = {'0': {'1'}, '1': {'0'}}
    assert not valid(edge, {'0': 3, '1': 2}, merged_pins)
    try:
        actual_commitments(anchored, {'0': 3})
    except AssertionError:
        pass
    else:
        raise AssertionError('contradictory anchor was accepted')
    checks, unsupported, certificate_counts = 0, 0, Counter()
    for adj in fixtures:
        vertices = sorted(adj)
        solutions = [dict(zip(vertices, row)) for row in product(range(1, 5), repeat=len(adj))
                     if valid(adj, dict(zip(vertices, row)), {})]
        pin_values = [()] + [(1,)]
        if adj == wheel:
            pin_values += list(product(range(1, 5), repeat=3))
        for values in pin_values:
            pins = dict(zip(vertices, values))
            before = [s for s in solutions if all(s[v] == c for v, c in pins.items())]
            if not before:
                continue
            domains = {v: ({pins[v]} if v in pins else
                          PALETTE - {pins[w] for w in adj[v] if w in pins}) for v in adj}
            for v in vertices:
                if v in pins:
                    continue
                for c in sorted(domains[v]):
                    cert = classify(adj, domains, pins, (v, c))
                    supported = any(s[v] == c for s in before)
                    unsupported += not supported
                    for name in ('boundary_symmetry', 'candidate_kempe', 'list_peeling'):
                        assert not cert[name]['passed'] or supported, (name, adj, pins, v, c)
                        certificate_counts[name] += cert[name]['passed']
                    checks += 1
    assert unsupported > 0
    write_new(prefix.with_suffix('.selftest.json'), {
        'passed': True, 'script_sha256': digest(Path(__file__)),
        'simple_labeled_graphs_n_le_4': len(fixtures) - 1,
        'additional_fixture': 'four-cycle wheel; all three-rim pin assignments',
        'supported_and_unsupported_candidate_checks': checks,
        'unsupported_candidates_checked': unsupported,
        'positive_certificates': dict(certificate_counts),
        'all_positive_certificates_independently_supported': True})
    print('selftest passed', checks)


def main():
    """Keep freeze, fixture verification and coverage runs separately replayable."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('stage', choices=['prepare', 'selftest', 'run'])
    parser.add_argument('--prefix', type=Path,
                        default=Path('outputs/safe-commit-certificate-coverage-v3-2026-10-18'))
    args = parser.parse_args()
    {'prepare': prepare, 'selftest': selftest, 'run': run}[args.stage](args.prefix)


if __name__ == '__main__':
    main()
