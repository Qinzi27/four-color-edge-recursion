"""Independently replay sufficient certificates against complete raw premises.

Only the standard library is imported.  No coloring producer, matrix closure,
coverage classifier or exact solver is imported or called.  Saved witnesses
are checked directly against all original separators, initial anchors and
incremental actual commitments.  The complete source and artifact byte hashes
are verified before classification.  Output is exclusive, never replacement.
"""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import gzip
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
COLORS = frozenset((1, 2, 3, 4))


def need(condition, label):
    """Keep evidence validation active even if Python optimizations are used."""
    if not condition:
        raise ValueError(label)


def load(path):
    """Read saved JSON without invoking project logic."""
    data = path.read_bytes()
    return json.loads(gzip.decompress(data) if path.suffix == '.gz' else data)


def byte_hash(path):
    """Use the exact file bytes for provenance binding."""
    return sha256(path.read_bytes()).hexdigest()


def walk(start, vertices, edges):
    """Find connectivity using edge scans, independent of producer adjacency BFS."""
    reached = {start}
    changed = True
    while changed:
        changed = False
        for a, b in edges:
            if a in vertices and b in vertices and ((a in reached) != (b in reached)):
                reached.update((a, b))
                changed = True
    return reached


def raw_graph(raw):
    """Reject unknown line kinds and reconstruct the real simple adjacency."""
    vertices = raw['sides']
    need(len(vertices) == len(set(vertices)), 'duplicate face identities')
    edges = set()
    kinds = Counter()
    for line in raw['lines']:
        a, b, kind = line['left'], line['right'], line['kind']
        kinds[kind] += 1
        need(a in vertices and b in vertices, 'line endpoint outside raw sides')
        need(kind in ('separator', 'bridge'), 'unrecognized physical line kind')
        if kind == 'separator':
            need(a != b, 'separator has equal face identities')
            edges.add(tuple(sorted((a, b))))
        else:
            need(a == b, 'bridge must have the same face on both sides')
    return vertices, sorted(edges), kinds


def merge_pins(raw, incremental):
    """Initial anchors are mathematical premises, not producer event deltas."""
    result = dict(raw.get('anchors', {}))
    for v, c in incremental.items():
        need(v not in result or result[v] == c, 'incremental commitment contradicts raw anchor')
        result[v] = c
    need(all(v in raw['sides'] and type(c) is int and c in COLORS for v, c in result.items()),
         'invalid literal commitment')
    return result


def verify_witness(witness, vertices, edges, pins):
    """Check a full assignment directly against original graph and every pin."""
    need(type(witness) is dict and set(witness) == set(vertices), 'witness identity coverage')
    need(all(type(c) is int and c in COLORS for c in witness.values()), 'witness color outside palette')
    need(all(witness[v] == c for v, c in pins.items()), 'witness violates an actual or initial anchor')
    need(all(witness[a] != witness[b] for a, b in edges), 'witness violates real separator')


def check_certificate(row, raw, domains, incremental, literal):
    """Recompute A/B and validate every list-peeling step, core and witness."""
    vertices, edges, _ = raw_graph(raw)
    pins = merge_pins(raw, incremental)
    need(row['commitments'] == pins, 'saved criteria omit or change a true premise')
    need(row['domains'] == {v: sorted(domains[v]) for v in vertices}, 'immediate predecessor domains differ')
    need(row['literal'] == literal, 'saved choice differs from actual event')
    target, color = literal
    need(target not in pins and color in domains[target], 'choice was fixed or outside saved candidate domain')
    need(all(domains[v] == {c} for v, c in pins.items()), 'anchor domain is not its actual singleton')
    neighbors = {v: {b if a == v else a for a, b in edges if v in (a, b)} for v in vertices}
    free = set(vertices) - set(pins)
    comp = walk(target, free, edges)
    boundary = {w for v in comp for w in neighbors[v] if w in pins}
    used = {pins[v] for v in boundary}
    forced = domains[target] == {color}
    symmetry = forced or not bool(domains[target] & used)
    expected_a = {'passed': symmetry, 'component': sorted(comp),
                  'boundary': sorted(boundary), 'boundary_colors': sorted(used)}
    need(row['forced'] == forced and row['boundary_symmetry'] == expected_a, 'color-permutation certificate differs')
    swaps = []
    for alternate in sorted(domains[target] - {color}):
        allowed = {v for v in vertices if domains[v] & {alternate, color}}
        reached = walk(target, allowed, edges)
        swaps.append({'other_color': alternate, 'component': sorted(reached),
                      'pinned_vertices': sorted(reached & set(pins))})
    kempe = all(not item['pinned_vertices'] for item in swaps)
    need(row['candidate_kempe'] == {'passed': kempe, 'swaps': swaps}, 'candidate Kempe certificate differs')
    trial = dict(pins, **{target: color})
    need(all(trial[a] != trial[b] for a, b in edges if a in trial and b in trial), 'trial pins internally conflict')
    lists = {v: set(COLORS) - {trial[w] for w in neighbors[v] if w in trial}
             for v in vertices if v not in trial}
    remaining = set(lists)
    cert = row['list_peeling']
    for step in cert['order']:
        v = step['vertex']
        need(v in remaining, 'peeling vertex repeated or pinned')
        need(step['list'] == sorted(lists[v]), 'peeling list is not raw-neighbor list')
        active_neighbors = neighbors[v] & remaining
        need(step['remaining_neighbors'] == sorted(active_neighbors), 'peeling degree evidence differs')
        need(len(active_neighbors) < len(lists[v]), 'peeling strict inequality false')
        remaining.remove(v)
    core = [{'vertex': v, 'list': sorted(lists[v]), 'neighbors': sorted(neighbors[v] & remaining)}
            for v in sorted(remaining)]
    need(cert['core'] == core, 'remaining core differs')
    need(all(len(neighbors[v] & remaining) >= len(lists[v]) for v in remaining), 'peeling stopped before its fixed point')
    passed_c = not remaining
    need(cert['passed'] == passed_c, 'peeling classification differs')
    if passed_c:
        verify_witness(cert['complete_witness'], vertices, edges, trial)
        # Independently replay the saved order, with direct neighbor exclusion.
        built = dict(trial)
        for step in reversed(cert['order']):
            v = step['vertex']
            available = lists[v] - {built[w] for w in neighbors[v] if w in built}
            need(bool(available), 'reverse peeling lacks a color')
            built[v] = min(available)
        need(cert['complete_witness'] == built, 'saved witness differs from claimed reverse construction')
    else:
        need(cert['complete_witness'] is None, 'failed peeling carries a purported witness')
    need(row['certified_by_any'] == (symmetry or kempe or passed_c), 'certificate union differs')
    return {'boundary_symmetry': symmetry, 'candidate_kempe': kempe,
            'list_peeling': passed_c, 'certified_by_any': symmetry or kempe or passed_c,
            'uncovered': not (symmetry or kempe or passed_c), 'forced': forced}


def review(prefix, output):
    """Audit all declared records and every first/continuation event once."""
    protocol_path = prefix.with_suffix('.protocol.json')
    result_path = prefix.with_suffix('.json')
    protocol, result = load(protocol_path), load(result_path)
    need(result['protocol_sha256'] == byte_hash(protocol_path), 'result protocol binding differs')
    for mapping in (protocol['sources'], protocol['input_sha256']):
        for name, expected in mapping.items():
            need(byte_hash(ROOT / name) == expected, 'source/input byte drift: ' + name)
    need(len(protocol['sources']) == 357, 'unexpected frozen source count')
    manifest = load(ROOT / 'outputs/quaternary-nogood-ablation-manifest-2026-10-18.json.gz')
    cases = {item['id']: item for item in manifest['population']['cases']}
    checked = load(ROOT / 'outputs/quaternary-nogood-ablation-check-2026-10-18.json')
    need(checked['passed'] and checked['evidence_checked'], 'upstream saved evidence not checked')
    rows = {(row['case_id'], row['event_id']): row for row in result['rows']}
    need(len(rows) == len(result['rows']), 'duplicate saved event certificates')
    used_rows, graph_keys, line_kinds = set(), set(), Counter()
    counts, stages, cohorts = Counter(), Counter(), {}
    for shard in protocol['shards']:
        saved = load(ROOT / shard)
        need(saved['status'] == 'complete' and saved['mode'] == 'off', 'unexpected input shard')
        case = cases[saved['id']]
        value = saved['result']
        raw = value['base']['scope']['original_input']
        need(raw == case['raw'], 'scope original input differs from independent manifest raw')
        need(not raw.get('states') and not raw.get('equal_names') and not raw.get('different_names'),
             'raw input contains derived restrictions')
        sides, _, kinds = raw_graph(raw)
        line_kinds.update(kinds)
        graph_keys.add(case['input']['key'])
        first, chain = value['first_step'], value['chain']
        need(chain['seed_step'] == first, 'continuation seed differs from recorded first event')
        need(first['parent'] == value['closure'], 'first event parent differs from actual initial closure')
        need(first['commitments_before'] == value['base']['scope']['commitments'], 'first predecessor commitments differ')
        events = []
        if first['kind'] != 'terminal':
            events.append(('first', first['parent']['domains'], first['commitments_before'], first))
            need(chain['initial_state']['domains'] == first['after']['domains'], 'chain starts before first-event state')
        else:
            need(chain['initial_state']['domains'] == first['parent']['domains'], 'terminal seed domains differ')
        need(chain['initial_state']['commitments'] == first['commitments_after'], 'chain initial commitments differ')
        current = chain['initial_state']
        for index, event in enumerate(chain['events']):
            need(event['index'] == index, 'chain index sequence differs')
            need(event['commitments_before'] == current['commitments'], 'chain immediate predecessor commitments differ')
            events.append(('chain-' + str(index), current['domains'], current['commitments'], event))
            current = {'domains': event['after']['domains'], 'commitments': event['commitments_after']}
        need(current['domains'] == chain['final_state']['domains']
             and current['commitments'] == chain['final_state']['commitments'], 'final state differs from last actual event')
        cohort = case['cohort']
        group = cohorts.setdefault(cohort, Counter())
        group['scenarios'] += 1
        for event_id, values, incremental, event in events:
            counts[event['kind']] += 1
            if event['kind'] != 'commit':
                continue
            target, color = event['literal']
            need(target not in incremental, 'actual target already committed')
            need(event['commitments_after'] == {**incremental, target: color}, 'commitment delta differs')
            need(len(values) == len(sides), 'predecessor domain length differs')
            domains = {v: set(d) for v, d in zip(sides, values)}
            need(all(type(c) is int and c in COLORS for d in domains.values() for c in d), 'domain colors invalid')
            key = (saved['id'], event_id)
            need(key in rows and key not in used_rows, 'event missing or counted twice')
            used_rows.add(key)
            verdict = check_certificate(rows[key], raw, domains, incremental, event['literal'])
            counts.update(verdict)
            group.update(verdict)
            group['commit'] += 1
            stages['first' if event_id == 'first' else 'chain'] += 1
    need(used_rows == set(rows), 'extra certificate rows outside actual executions')
    for name, amount in result['counts'].items():
        need(counts[name] == amount, 'saved count differs: ' + name)
    need(len(protocol['shards']) == result['cases'] == 86, 'case coverage differs')
    selftest_path = prefix.with_suffix('.selftest.json')
    selftest = load(selftest_path)
    scripts = [name for name in protocol['input_sha256'] if name.endswith('.py')]
    need(len(scripts) == 1 and selftest['script_sha256'] == protocol['input_sha256'][scripts[0]],
         'selftest script byte binding differs')
    need(selftest['passed'] and selftest['supported_and_unsupported_candidate_checks'] == 2040
         and selftest['unsupported_candidates_checked'] == 24, 'selftest declared results differ')
    report = {'passed': True, 'review_script_sha256': byte_hash(Path(__file__)),
              'protocol_sha256': byte_hash(protocol_path), 'result_sha256': byte_hash(result_path),
              'selftest_sha256': byte_hash(selftest_path), 'frozen_sources_verified': len(protocol['sources']),
              'input_hashes_verified': len(protocol['input_sha256']),
              'cases': len(protocol['shards']), 'distinct_drawing_keys': len(graph_keys),
              'counts': dict(counts), 'stages': dict(stages), 'cohorts': {k: dict(v) for k, v in cohorts.items()},
              'line_kinds': dict(line_kinds), 'raw_anchors_included_for_every_event': True,
              'all_saved_complete_witnesses_checked_against_raw_edges_and_all_pins': True,
              'first_step_counted_once': True, 'immediate_predecessors_checked': True,
              'producer_calls': 0, 'exact_solver_calls': 0, 'coverage_module_imports': 0,
              'selftest_rerun': False, 'selftest_review': 'source inspection and script/result byte binding; no fixture rerun',
              'scope': 'Only 86 off-mode saved scenarios: correlated regression/development paths, not independent new inputs or a universal theorem.'}
    with output.open('x', encoding='utf-8') as handle:
        json.dump(report, handle, ensure_ascii=False, indent=2)
        handle.write('\n')
    print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--prefix', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    review(args.prefix, args.output)
