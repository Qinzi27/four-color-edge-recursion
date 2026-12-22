"""Independent standard-library review of the saved paired ablation summary.

This supplementary script is outside the 357 formally frozen sources. It
checks bytes, raw-edge SAT witnesses, singleton final colors, complete paired
state comparisons and summary arithmetic. It imports no project module,
performs no coloring search and does not re-prove UNSAT trees, geometry or
structural rule certificates. Run only after the formal timed run has ended.
"""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import zip_longest
from pathlib import Path
import gzip
import json
import math


ROOT = Path(__file__).resolve().parents[1]
VERSION = 'quaternary-nogood-ablation-independent-summary-review-v1'


def need(condition, message):
    """Keep checks active under optimized Python, with portable diagnostics."""
    if not condition:
        raise ValueError(message)


def canonical(value):
    """Preserve literal JSON types rather than equating booleans and integers."""
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(',', ':'), allow_nan=False)


def same(left, right, message):
    """Use full-content equality; hashes alone are never the state comparison."""
    need(canonical(left) == canonical(right), message)


def digest(value):
    """Match the public canonical JSON fingerprint convention independently."""
    return sha256(canonical(value).encode('utf-8')).hexdigest()


def file_hash(path):
    """Hash original bytes, including gzip containers and original line endings."""
    return sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    """Read JSON without importing the producer or its parsing helpers."""
    data = Path(path).read_bytes()
    return json.loads((gzip.decompress(data) if Path(path).suffix == '.gz' else data).decode('utf-8'))


def confined(name):
    """All read references must resolve inside this repository."""
    path = (ROOT / name).resolve()
    path.relative_to(ROOT)
    return path


def referenced(ref):
    """Bind exact artifact bytes before loading any saved evidence."""
    same(sorted(ref), ['path', 'sha256'], 'reference fields')
    path = confined(ref['path'])
    same(file_hash(path), ref['sha256'], 'reference byte drift: ' + ref['path'])
    return read(path)


def raw_graph(row):
    """Construct the oracle problem from raw physical separators and anchors."""
    raw = row['raw']
    need(not raw.get('states') and not raw.get('equal_names') and not raw.get('different_names'),
         'derived restrictions in raw oracle input')
    names = raw['sides']
    need(len(set(names)) == len(names), 'duplicate side identity')
    positions = {name: i for i, name in enumerate(names)}
    edges = sorted({tuple(sorted((positions[line['left']], positions[line['right']])))
                    for line in raw['lines'] if line['kind'] == 'separator'})
    need(all(a != b for a, b in edges), 'raw separator self adjacency')
    fixed = {positions[name]: color for name, color in raw.get('anchors', {}).items()}
    return names, positions, edges, fixed


def valid_colors(colors, names, edges, fixed):
    """Check an explicit complete witness directly against the original graph."""
    need(type(colors) is list and len(colors) == len(names), 'witness length')
    need(all(type(color) is int and 1 <= color <= 4 for color in colors), 'witness color')
    need(all(colors[a] != colors[b] for a, b in edges), 'witness violates raw separator')
    need(all(colors[i] == color for i, color in fixed.items()), 'witness violates literal')


def contains(matrix, domains, colors):
    """Check both unary domains and every ordered binary relation entry."""
    return (all(color in domains[i] for i, color in enumerate(colors)) and
            all(matrix[i][j] & (1 << (4 * (a - 1) + b - 1))
                for i, a in enumerate(colors) for j, b in enumerate(colors)))


def events(result):
    """Include the separate first decision before all chain events."""
    if result is None or result['first_step'] is None:
        return []
    first = result['first_step']
    items = [('first_step', None, first)] if first['kind'] != 'terminal' else []
    return items + [('chain', i, event) for i, event in enumerate(result['chain']['events'])]


def state(document, matrix, domains, status, commitments, assumption=None):
    """Keep the complete semantic state, excluding its proof-container history."""
    return {'document': document, 'relations': matrix, 'domains': domains,
            'status': status, 'commitments': commitments, 'assumption': assumption}


def state_path(result):
    """Independently flatten base, closure, all trials/after states and final."""
    base = result['base']
    outcome = base['outcome']
    path = [{'stage': 'base', 'state': state(base['document'], outcome['relations'],
             outcome['domains'], outcome['status'], {})}]
    closed = result['closure']
    if closed is None:
        return path
    path.append({'stage': 'initial-closure', 'state': state(base['document'],
        closed['closure']['relations'], closed['domains'], closed['status'], {})})
    for number, (_, _, event) in enumerate(events(result)):
        for phase in ('trial', 'after'):
            part = event[phase]
            path.append({'stage': f'event-{number}-{phase}', 'state': state(part['document'],
                part['closure']['relations'], part['domains'], part['status'],
                event['commitments_before' if phase == 'trial' else 'commitments_after'],
                event['literal'] if phase == 'trial' else None)})
    last = result['chain']['final_state']
    path.append({'stage': 'final', 'state': state(last['document'], last['relations'],
        last['domains'], last['status'], last['commitments'])})
    return path


def deletion_counts(before, after, fixed):
    """Decode color-pair sets and count unordered losses under explicit literals."""
    unary = binary = 0
    for i in range(len(before)):
        for j in range(i, len(before)):
            old = {(a, b) for a in range(1, 5) for b in range(1, 5)
                   if before[i][j] & (1 << (4 * (a - 1) + b - 1))}
            new = {(a, b) for a in range(1, 5) for b in range(1, 5)
                   if after[i][j] & (1 << (4 * (a - 1) + b - 1))}
            for a, b in old - new:
                if fixed.get(i, a) != a or fixed.get(j, b) != b:
                    continue
                if i == j:
                    unary += a == b
                else:
                    binary += 1
    return unary, binary


def compare(row, on, off):
    """Rebuild the report comparison from the two full saved traces."""
    result = {'id': row['id'], 'cohort': row['cohort'],
              'comparable': on['status'] == off['status'] == 'complete',
              'on_seconds': on['producer_seconds'], 'off_seconds': off['producer_seconds']}
    if not result['comparable']:
        return result
    left, right = on['result'], off['result']
    same(left['base'], right['base'], 'paired full initialization')
    same(left['selection'], right['selection'], 'paired full candidate census')
    paths = [state_path(value) for value in (left, right)]
    fields = ('kind', 'literal', 'selection', 'commitments_before', 'commitments_after')
    choices = [[{key: event[key] for key in fields} for _, _, event in events(value)]
               for value in (left, right)]
    differences = []
    for position, (a, b) in enumerate(zip_longest(*paths)):
        if canonical(a) != canonical(b):
            differences.append({'position': position, 'on_stage': a['stage'] if a else None,
                'off_stage': b['stage'] if b else None,
                'on_state_sha256': digest(a), 'off_state_sha256': digest(b)})
    unary = binary = 0
    if left['closure'] is not None and right['closure'] is not None:
        on_matrix, off_matrix = [value['closure']['closure']['relations'] for value in (left, right)]
        need(all(a & ~b == 0 for row_a, row_b in zip(on_matrix, off_matrix)
                 for a, b in zip(row_a, row_b)), 'on closure does not refine off')
        unary, binary = deletion_counts(off_matrix, on_matrix, raw_graph(row)[3])
    result.update(initial_base_identical=True, initial_selection_identical=True,
        event_sequence_identical=canonical(choices[0]) == canonical(choices[1]),
        state_path_identical=not differences,
        final_state_identical=canonical(paths[0][-1]['state']) == canonical(paths[1][-1]['state']),
        first_difference=differences[0] if differences else None,
        differing_state_positions=len(differences), initial_extra_unary=unary,
        initial_extra_binary=binary, on_new_events=len(choices[0]), off_new_events=len(choices[1]),
        on_learned=sum(p['status'] == 'learned' for p in left['probes']),
        off_learned=sum(p['status'] == 'learned' for p in right['probes']))
    return result


def premises_and_prefixes(result):
    """Map phase labels to actual commitments; trials add one temporary literal."""
    premises, prefixes = {('initial', None, 'initial'): {}}, {}
    if result is None:
        return premises, prefixes
    initial = result['base']['outcome']
    prefixes['initial', None, 'initial'] = (initial['relations'], initial['domains'])
    if result['first_step'] is None:
        return premises, prefixes
    first = result['first_step']
    parent = first['parent']
    prefixes['first_step', None, 'before'] = (parent['closure']['relations'], parent['domains'])
    premises['first_step', None, 'before'] = first['commitments_before']
    chain = result['chain']
    current = chain['initial_state']
    prefixes['chain', None, 'initial'] = (current['relations'], current['domains'])
    premises['chain', None, 'initial'] = current['commitments']
    for namespace, index, event in events(result):
        key = (namespace, index)
        premises[key + ('before',)] = event['commitments_before']
        premises[key + ('trial',)] = {**event['commitments_before'], event['literal'][0]: event['literal'][1]}
        premises[key + ('after',)] = event['commitments_after']
        if namespace == 'chain':
            prefixes[key + ('before',)] = (current['relations'], current['domains'])
        part = event['after']
        prefixes[key + ('after',)] = (part['closure']['relations'], part['domains'])
        current = {'relations': part['closure']['relations'], 'domains': part['domains']}
    return premises, prefixes


def audit_run(row, saved, audit):
    """Check raw SAT witnesses, obligation premises, actual prefixes and counts."""
    result = saved['result']
    names, positions, edges, original = raw_graph(row)
    same(saved['input_sha256'], digest(row), 'shard complete input binding')
    same([saved['id'], audit['id']], [row['id'], row['id']], 'run identity')
    if result is not None:
        same(result['mode'], saved['mode'], 'embedded mode')
        same(result['base']['scope']['original_input'], row['raw'], 'embedded raw input')
        need(result['oracle_feedback_to_producer'] is False and result['old_colors_read'] is False,
             'feedback or archived-color claim')
        if saved['mode'] == 'off':
            same(result['probes'], [], 'off must execute no pair probes')
            if result['closure'] is not None:
                same(result['closure']['records'], [], 'off cannot inherit learned clauses')
    records = audit['oracle_records']
    status_counts = Counter()
    for record in records:
        query = record['anchors']
        need(all(type(i) is int and 0 <= i < len(names) and type(c) is int and 1 <= c <= 4
                 for i, c in query), 'query literal type or range')
        fixed = dict(query)
        same(query, [[i, c] for i, c in sorted(fixed.items())], 'query canonical uniqueness')
        need(all(fixed.get(i) == color for i, color in original.items()), 'query loses raw anchor')
        exact = record['result']
        same(exact['input_sha256'], digest({'n': len(names), 'edges': [list(e) for e in edges],
             'anchors': query}), 'oracle certificate raw premise digest')
        need(exact['status'] in ('sat', 'unsat', 'unknown'), 'invalid exact status')
        status_counts[exact['status']] += 1
        if exact['status'] == 'sat':
            valid_colors(exact['witness'], names, edges, fixed)
        elif exact['status'] == 'unknown':
            need(exact['witness'] is None and exact['certificate'] is None, 'unknown must not claim proof')
    premises, prefixes = premises_and_prefixes(result)
    actual = {}
    for item in audit['obligations']:
        need(item['kind'] in ('extendibility', 'unary', 'pair', 'rejection'), 'obligation kind')
        same(item['expected'], 'sat' if item['kind'] == 'extendibility' else 'unsat',
             'obligation expected status')
        key = (item['namespace'], item['event_index'], item['phase'])
        fixed = dict(original)
        for name, color in list(premises[key].items()) + item['literals']:
            index = positions[name]
            need(index not in fixed or fixed[index] == color, 'contradictory query premise')
            fixed[index] = color
        index = item['oracle_index']
        need(type(index) is int and 0 <= index < len(records), 'oracle index')
        same(records[index]['anchors'], [[i, c] for i, c in sorted(fixed.items())], 'obligation raw query')
        same(item['status'], records[index]['result']['status'], 'obligation exact status')
        if item['kind'] == 'extendibility':
            need(key not in actual, 'duplicate actual prefix obligation')
            actual[key] = item
    same(sorted(actual, key=canonical), sorted((premises_key for premises_key in premises
         if premises_key[2] != 'trial'), key=canonical), 'complete actual prefix obligation labels')
    expected_witnesses = []
    for key, (matrix, domains) in prefixes.items():
        index = actual[key]['oracle_index']
        exact = records[index]['result']
        retained = contains(matrix, domains, exact['witness']) if exact['status'] == 'sat' else None
        expected_witnesses.append({'namespace': key[0], 'event_index': key[1], 'phase': key[2],
                                  'oracle_index': index, 'retained': retained})
    # Prefix serialization order is immaterial; its exact identities and content are not.
    key_order = lambda value: canonical([value['namespace'], value['event_index'], value['phase']])
    same(sorted(audit['witnesses'], key=key_order), sorted(expected_witnesses, key=key_order),
         'complete full-matrix witness retention')
    ev = events(result)
    expected_steps = []
    for number, (namespace, index, event) in enumerate(ev):
        before, after = actual[namespace, index, 'before'], actual[namespace, index, 'after']
        rejected = next((o for o in audit['obligations'] if o['kind'] == 'rejection'
                        and o['namespace'] == namespace and o['event_index'] == index), None)
        expected_steps.append({'step_index': number, 'namespace': namespace, 'event_index': index,
            'kind': event['kind'], 'literal': event['literal'], 'before_status': before['status'],
            'after_status': after['status'], 'before_oracle_index': before['oracle_index'],
            'after_oracle_index': after['oracle_index'],
            'rejection_status': rejected['status'] if rejected else None,
            'rejection_oracle_index': rejected['oracle_index'] if rejected else None,
            'lost_extendibility': before['status'] == 'sat' and after['status'] == 'unsat'})
    same(audit['steps'], expected_steps, 'event safety summary')
    final_status = 'not-run' if result is None else (result['chain']['final_state']['status']
                   if result['chain'] is not None else result['base']['outcome']['status'])
    if final_status == 'solved':
        final = result['chain']['final_state']
        need(all(len(domain) == 1 for domain in final['domains']), 'solved needs singleton domains')
        colors = [domain[0] for domain in final['domains']]
        valid_colors(colors, names, edges, original)
        need(all(colors[positions[n]] == c for n, c in final['commitments'].items()),
             'final colors violate actual commitments')
        need(contains(final['relations'], final['domains'], colors), 'final matrix excludes final colors')
    obligations = audit['obligations']
    deleted = [o for o in obligations if o['kind'] in ('unary', 'pair')]
    probes = result['probes'] if result is not None else []
    learned = sum(p['status'] == 'learned' for p in probes)
    counts = {'pair_probes': len(probes), 'learned': learned, 'inconclusive': len(probes) - learned,
        'new_events': len(ev), 'new_commits': sum(e['kind'] == 'commit' for _, _, e in ev),
        'new_rejections': sum(e['kind'] == 'reject' for _, _, e in ev),
        'first_step_new_events': sum(n == 'first_step' for n, _, _ in ev),
        'chain_new_events': sum(n == 'chain' for n, _, _ in ev),
        'actual_prefix_obligations': len(actual), 'obligations': len(obligations),
        'oracle_queries': len(records), 'failed_obligations': sum(o['status'] not in ('unknown', o['expected']) for o in obligations),
        'unknown_obligations': sum(o['status'] == 'unknown' for o in obligations),
        'unary_deletion_obligations': sum(o['kind'] == 'unary' for o in deleted),
        'binary_deletion_obligations': sum(o['kind'] == 'pair' for o in deleted),
        'initial_deletion_obligations': sum(o['namespace'] == 'initial' for o in deleted),
        'verified_unsat_deletions': sum(o['status'] == 'unsat' for o in deleted),
        'unsound_deletions': sum(o['status'] == 'sat' for o in deleted),
        'retained_witnesses': sum(w['retained'] is True for w in expected_witnesses)}
    for key, value in counts.items():
        same(audit['summary'][key], value, 'per-run count: ' + key)
    same([audit['summary']['completed'], audit['summary']['final_status']],
         [final_status == 'solved', final_status], 'final status summary')
    prefix_passed = (result is not None and counts['failed_obligations'] == 0
                     and counts['unknown_obligations'] == 0
                     and all(w['retained'] is True for w in expected_witnesses))
    same([audit['summary']['prefix_audit_passed'], audit['summary']['passed']],
         [prefix_passed, prefix_passed and final_status == 'solved'], 'per-run pass arithmetic')
    return counts, status_counts, final_status == 'solved'


def review(manifest_path, report_path):
    """Check complete saved coverage and reconstruct all paired comparisons."""
    manifest, report = read(manifest_path), read(report_path)
    same([manifest['version'], report['version']],
         ['quaternary-nogood-ablation-finite-audit-v1'] * 2, 'formal version')
    same(report['manifest_sha256'], file_hash(manifest_path), 'report manifest binding')
    same(report['status'], 'complete', 'formal run not complete')
    frozen = manifest['source_sha256']
    need(len(frozen) == 357, 'expected exactly 357 frozen sources')
    for name, checksum in frozen.items():
        same(file_hash(confined(name)), checksum, 'frozen source drift: ' + name)
    population = manifest['population']
    same(manifest['population_sha256'], digest(population), 'full population digest')
    referenced(population['parent'])
    referenced(population['control_manifest'])
    rows = population['cases']
    need(len(rows) == 86 and len({row['id'] for row in rows}) == 86, '86 distinct pairs')
    producer = referenced(report['producer'])
    same([producer['manifest_sha256'], producer['status'], producer['runs'],
          producer['oracle_calls_before_checkpoint'], producer['oracle_feedback']],
         [file_hash(manifest_path), 'complete', 172, 0, False], 'complete all-mode barrier')
    refs = producer['checkpoints']
    same([len(refs), len(report['audits']), len(report['comparisons'])], [172, 172, 86], 'full evidence coverage')
    need(len({ref['artifact']['path'] for ref in refs}) == 172, 'duplicate producer artifact')
    order = [(i, row, mode) for i, row in enumerate(rows)
             for mode in (('on', 'off') if i % 2 == 0 else ('off', 'on'))]
    mode_counts = {mode: Counter() for mode in ('on', 'off')}
    statuses, saved_runs, solved = Counter(), {}, Counter()
    for (index, row, mode), ref, wrapped in zip(order, refs, report['audits']):
        same([ref['pair_index'], ref['id'], ref['mode']], [index, row['id'], mode], 'ordered reference')
        same([wrapped['id'], wrapped['mode']], [row['id'], mode], 'ordered audit wrapper')
        saved = referenced(ref['artifact'])
        same(saved['mode'], mode, 'shard mode')
        need(type(saved['producer_seconds']) in (int, float) and math.isfinite(saved['producer_seconds'])
             and saved['producer_seconds'] >= 0, 'invalid run duration')
        counts, statuses_one, complete = audit_run(row, saved, wrapped['evidence'])
        mode_counts[mode].update(counts)
        statuses.update(statuses_one)
        solved[mode] += complete
        saved_runs[row['id'], mode] = saved
    comparisons = [compare(row, saved_runs[row['id'], 'on'], saved_runs[row['id'], 'off']) for row in rows]
    same(report['comparisons'], comparisons, 'all full-state comparisons')
    same([producer['new_events'], producer['pair_probes']],
         [sum(c['new_events'] for c in mode_counts.values()), sum(c['pair_probes'] for c in mode_counts.values())],
         'barrier event and probe totals')
    summary = report['summary']
    for mode, counts in mode_counts.items():
        for key, value in counts.items():
            same(summary['by_mode'][mode][key], value, 'mode summary: ' + mode + '/' + key)
        same(summary['by_mode'][mode]['completed_cases'], solved[mode], 'mode solved count')
    for cohort, saved_cohort in summary['cohorts'].items():
        selected = [c for c in comparisons if c['cohort'] == cohort]
        complete = [c for c in selected if c['comparable']]
        times = {mode: sum(c[mode + '_seconds'] for c in selected) for mode in ('on', 'off')}
        expected = {'pairs': len(selected), 'comparable_pairs': len(complete),
            **{key: sum(c[key] for c in complete) for key in ('event_sequence_identical', 'state_path_identical',
               'final_state_identical', 'initial_extra_unary', 'initial_extra_binary', 'on_learned', 'off_learned')},
            'producer_seconds': times, 'on_minus_off_seconds': times['on'] - times['off'],
            'on_over_off_ratio': times['on'] / times['off'] if times['off'] else None,
            'on_slower_pairs': sum(c['on_seconds'] > c['off_seconds'] for c in selected)}
        same(saved_cohort, expected, 'cohort summary: ' + cohort)
    same(sorted(summary['cohorts']), sorted({row['cohort'] for row in rows}), 'cohort coverage')
    for key, value in {'pairs': 86, 'runs': 172,
        'all_pairs_comparable': all(c['comparable'] for c in comparisons),
        'all_decisions_identical': all(c.get('event_sequence_identical') is True for c in comparisons),
        'all_final_states_identical': all(c.get('final_state_identical') is True for c in comparisons),
        'oracle_feedback': False}.items():
        same(summary[key], value, 'overall summary: ' + key)
    same(report['passed'], summary['passed'], 'report passed label')
    same(summary['passed'], all(a['evidence']['summary']['passed'] for a in report['audits'])
         and all(c['comparable'] for c in comparisons), 'overall pass arithmetic')
    # Detect source mutation during this supplementary review as well.
    for name, checksum in frozen.items():
        same(file_hash(confined(name)), checksum, 'source changed during review: ' + name)
    return {'version': VERSION, 'passed': True, 'formal_report_passed': report['passed'],
        'manifest_sha256': file_hash(manifest_path), 'report_sha256': file_hash(report_path),
        'review_script_sha256': file_hash(__file__), 'formal_source_count': 357,
        'review_is_formal_source': False, 'producer_artifacts_checked': 172, 'pairs_checked': 86,
        'raw_sat_witnesses_checked': statuses['sat'], 'bound_unsat_records_not_reproved': statuses['unsat'],
        'unknown_records': statuses['unknown'], 'raw_final_colorings_checked': dict(solved),
        'counts_by_mode': {mode: dict(counts) for mode, counts in mode_counts.items()},
        'cohorts': summary['cohorts'], 'producer_calls': 0, 'oracle_search_calls': 0,
        'project_module_imports': 0, 'unsat_tree_replays': 0,
        'scope': 'Supplementary byte, raw-witness, complete-state comparison and summary review; '
                 'does not re-prove UNSAT trees, geometry or structural rule certificates.'}


def main():
    """Write one new JSON report exclusively; never overwrite any frozen file."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--manifest', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    destination = args.output.resolve()
    destination.relative_to(ROOT / 'outputs')
    need(not destination.exists(), 'review output already exists; choose a unique name')
    value = review(args.manifest, args.report)
    with destination.open('x', encoding='utf-8', newline='\n') as handle:
        handle.write(canonical(value) + '\n')
    print(canonical(value))


if __name__ == '__main__':
    main()
