"""Post-freeze stdlib review of the saved 2026-10-09 continuation-chain experiment.

This script is supplementary and is not one of the 341 frozen sources. It
checks bytes, identities, state bookkeeping, original exact-query premises,
phase deduplication, SAT witnesses and all statistics. It never imports project
modules, runs a producer, searches colorings or re-proves an UNSAT tree. The
formal independent chain checker remains necessary for mathematical proofs.
Future archived decisions are inspected retrospectively, after production.
"""

from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import gzip
import json
import math
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = 'outputs/quaternary-nogood-chain-manifest-2026-10-09.json.gz'
REPORT = 'outputs/quaternary-nogood-chain-2026-10-09.json.gz'
CHECK = 'outputs/quaternary-nogood-chain-check-2026-10-09.json'
VERSION = 'post-freeze-stdlib-nogood-chain-review-v1'


def require(condition, message):
    """Keep validation active under optimized Python execution."""
    if not condition:
        raise AssertionError(message)


def canonical(value):
    """Retain literal JSON types instead of accepting bool/int aliases."""
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':'), allow_nan=False)


def same(actual, expected, message):
    """Require full typed content equality; hashes never replace this comparison."""
    require(canonical(actual) == canonical(expected), message)


def digest(value):
    """Hash semantic JSON separately from source and compressed artifact bytes."""
    return sha256(canonical(value).encode('utf-8')).hexdigest()


def checksum(path):
    """Preserve source line endings and compression bytes when checking provenance."""
    return sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    """Read ordinary or gzip JSON with no project parser dependency."""
    path = Path(path)
    raw = path.read_bytes()
    return json.loads((gzip.decompress(raw) if path.suffix == '.gz' else raw).decode('utf-8'))


def reference(path):
    """Save portable references without private machine paths."""
    path = Path(path).resolve()
    return {'path': path.relative_to(ROOT.resolve()).as_posix(), 'sha256': checksum(path)}


def bind(ref, checked):
    """Check referenced bytes and reject path escapes before parsing evidence."""
    require(type(ref) is dict and set(ref) == {'path', 'sha256'}, 'reference fields')
    path = (ROOT / ref['path']).resolve()
    path.relative_to(ROOT.resolve())
    same(checksum(path), ref['sha256'], 'reference changed: ' + ref['path'])
    checked[ref['path']] = ref['sha256']
    return path


def nested_references(value):
    """Enumerate declared ancestry references, without interpreting old oracle answers."""
    if type(value) is dict:
        if set(value) == {'path', 'sha256'}:
            yield value
        else:
            for child in value.values():
                yield from nested_references(child)
    elif type(value) is list:
        for child in value:
            yield from nested_references(child)


def write_new(path, value):
    """Exclusively save one supplemental result, never replacing an earlier report."""
    with Path(path).open('x', encoding='utf-8', newline='\n') as handle:
        json.dump(value, handle, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False)
        handle.write('\n')


def pairs(mask):
    """Decode four-by-four ordered literal color pairs independently of all producers."""
    require(type(mask) is int and 0 <= mask <= 65535, 'literal matrix mask')
    return {(a, b) for a in range(1, 5) for b in range(1, 5)
            if mask & (1 << (4 * (a - 1) + b - 1))}


def matrix_sets(matrix, n):
    """Check dimensions, literal masks, diagonal identity and transpose consistency."""
    require(type(matrix) is list and len(matrix) == n
            and all(type(row) is list and len(row) == n for row in matrix), 'matrix dimensions')
    decoded = [[pairs(mask) for mask in row] for row in matrix]
    for i in range(n):
        require(all(a == b for a, b in decoded[i][i]), 'nonidentity diagonal')
        for j in range(n):
            same(sorted(decoded[i][j]), sorted((b, a) for a, b in decoded[j][i]), 'transpose differs')
    return decoded


def state_summary(state):
    """Recompute diagonal domains, status and mass; this is not a proof of preservation."""
    n = len(state['document']['sides'])
    decoded = matrix_sets(state['relations'], n)
    domains = [sorted(a for a, _ in decoded[i][i]) for i in range(n)]
    status = ('conflict' if any(not item for row in decoded for item in row)
              else 'solved' if all(len(values) == 1 for values in domains) else 'underdetermined')
    same([state['domains'], state['status']], [domains, status], 'state projection/status')
    return sum(map(len, domains))


def initial_from_seed(seed):
    """Read the retained saved event rather than restarting from its old parent state."""
    if seed['kind'] == 'terminal':
        parent = seed['parent']
        return {'document': parent['base']['document'], 'relations': parent['closure']['relations'],
                'domains': parent['domains'], 'status': parent['status'], 'commitments': seed['commitments_after']}
    return after_state(seed)


def after_state(event):
    """Reconstruct a persistent state from the entire retained stage and real commitments."""
    stage = event['after']
    return {'document': stage['document'], 'relations': stage['closure']['relations'],
            'domains': stage['domains'], 'status': stage['status'], 'commitments': event['commitments_after']}


def raw_problem(raw, commitments):
    """Use only original physical separators and literal anchors in exact-query premises."""
    require(not raw.get('states') and not raw.get('equal_names') and not raw.get('different_names'), 'derived raw premise')
    names = raw['sides']
    positions = {name: i for i, name in enumerate(names)}
    edges = sorted({tuple(sorted((positions[line['left']], positions[line['right']])))
                    for line in raw['lines'] if line['kind'] == 'separator'})
    require(all(a != b for a, b in edges), 'separator self-edge')
    fixed = {}
    for source in (raw.get('anchors', {}), commitments):
        for name, color in source.items():
            require(name in positions and type(color) is int and color in range(1, 5), 'invalid literal anchor')
            i = positions[name]
            require(i not in fixed or fixed[i] == color, 'anchor overwrite')
            fixed[i] = color
    return names, edges, fixed


def deletions(names, baseline, final, fixed):
    """Derive every unary and undirected binary loss by independent literal-set subtraction."""
    before, after = matrix_sets(baseline, len(names)), matrix_sets(final, len(names))
    require(all(after[i][j] <= before[i][j] for i in range(len(names)) for j in range(len(names))), 'relation expanded')
    result = []
    for i, name in enumerate(names):
        for color in sorted(a for a, _ in before[i][i] - after[i][i]):
            if i not in fixed or fixed[i] == color:
                result.append({'kind': 'unary', 'literals': [[name, color]]})
    for i, j in combinations(range(len(names)), 2):
        for a, b in sorted(before[i][j] - after[i][j]):
            if (i not in fixed or fixed[i] == a) and (j not in fixed or fixed[j] == b):
                result.append({'kind': 'pair', 'literals': [[names[i], a], [names[j], b]]})
    return result


def chain_bookkeeping(chain, seed):
    """Reconstruct every actual state, commitment, strict mass decrease and stop reason.

    Structural and closure proof traces are not re-proved here; the formal
    saved checker already binds and verifies them. This independent pass
    catches state rollback, omitted commitments, wrong counts and summaries.
    """
    same(chain['seed_step'], seed, 'full seed event')
    same(chain['step_limit'], 44, 'declared chain limit')
    same([chain['oracle_feedback_to_producer'], chain['old_colors_read']], [False, False], 'producer isolation flags')
    current = initial_from_seed(seed)
    same(chain['initial_state'], current, 'actual seed continuation')
    initial_mass = state_summary(current)
    prefixes, joint = [(None, 'initial', current)], []
    require(len(chain['events']) <= chain['step_limit'], 'chain event bound')
    for number, event in enumerate(chain['events']):
        same(event['index'], number, 'event allocation')
        require(current['status'] == 'underdetermined', 'event after terminal state')
        same(event['commitments_before'], current['commitments'], 'immediate before commitments')
        side, color = event['literal']
        require(type(color) is int, 'literal color type')
        names = current['document']['sides']
        same(color, min(current['domains'][names.index(side)]), 'lowest surviving name')
        mass_before = state_summary(current)
        expected = dict(current['commitments'])
        require(event['kind'] in ('commit', 'reject'), 'new event kind')
        if event['kind'] == 'commit':
            require(event['trial']['status'] != 'conflict', 'conflicting commitment')
            expected[side] = color
            same(event['trial'], event['after'], 'complete committed trial')
        else:
            same(event['trial']['status'], 'conflict', 'unrefuted rejection')
        same(event['commitments_after'], expected, 'actual monotone commitments')
        after = after_state(event)
        mass_after = state_summary(after)
        same([event['mass_before'], event['mass_after']], [mass_before, mass_after], 'mass telemetry')
        require(mass_after < mass_before, 'nondecreasing mass')
        require(all(new & ~old == 0 for left, right in zip(current['relations'], after['relations'])
                    for old, new in zip(left, right)), 'resurrected binary relation')
        prefixes += [(number, 'before', current), (number, 'after', after)]
        for phase in ('trial', 'after'):
            stage = event[phase]
            delta = deletions(names, stage['structural_outcome']['relations'], stage['closure']['relations'], {})
            joint.append({'event_index': number, 'phase': phase,
                          'unary': sum(d['kind'] == 'unary' for d in delta),
                          'binary': sum(d['kind'] == 'pair' for d in delta)})
        current = after
    same(chain['final_state'], current, 'full final state')
    expected_stop = current['status'] if current['status'] != 'underdetermined' else 'step-limit-exhausted'
    same(chain['stop_reason'], expected_stop, 'stop reason')
    if expected_stop == 'step-limit-exhausted':
        same(len(chain['events']), chain['step_limit'], 'premature budget stop')
    return prefixes, joint, initial_mass, state_summary(current)


def queries_and_obligations(raw, chain):
    """Independently reconstruct phase-local baselines and scope-local tuple deduplication."""
    names, edges, _ = raw_problem(raw, chain['initial_state']['commitments'])
    positions = {name: i for i, name in enumerate(names)}
    queries, indices, obligations = [], {}, []
    def add(kind, index, phase, commitments, literals, expected):
        """No derived state or nogood is introduced as an exact query premise."""
        _, _, fixed = raw_problem(raw, commitments)
        for name, color in literals:
            i = positions[name]
            require(i not in fixed or fixed[i] == color, 'query contradicts fixed literal')
            fixed[i] = color
        identity = tuple(sorted(fixed.items()))
        if identity not in indices:
            indices[identity] = len(queries)
            queries.append([list(pair) for pair in identity])
        obligations.append({'kind': kind, 'event_index': index, 'phase': phase,
                            'literals': literals, 'expected': expected, 'oracle_index': indices[identity]})
    def removed(index, phase, commitments, baseline, final):
        """The immediate previous matrix is the baseline, never an already narrowed outcome."""
        _, _, fixed = raw_problem(raw, commitments)
        for item in deletions(names, baseline, final, fixed):
            add(item['kind'], index, phase, commitments, item['literals'], 'unsat')
    current = chain['initial_state']
    add('extendibility', None, 'initial', current['commitments'], [], 'sat')
    removed(None, 'initial', current['commitments'], chain['seed_step']['parent']['base']['outcome']['relations'], current['relations'])
    for number, event in enumerate(chain['events']):
        add('extendibility', number, 'before', current['commitments'], [], 'sat')
        if event['kind'] == 'reject':
            add('rejection', number, 'trial', current['commitments'], [event['literal']], 'unsat')
        after = after_state(event)
        add('extendibility', number, 'after', after['commitments'], [], 'sat')
        side, color = event['literal']
        temporary = {**current['commitments'], side: color}
        removed(number, 'trial', temporary, current['relations'], event['trial']['closure']['relations'])
        removed(number, 'after', after['commitments'], current['relations'], after['relations'])
        current = after
    return names, edges, queries, obligations


def witness_valid(n, edges, fixed, colors):
    """Verify saved raw SAT assignments directly without any search or project helper."""
    return (type(colors) is list and len(colors) == n
            and all(type(c) is int and c in range(1, 5) for c in colors)
            and all(colors[i] == c for i, c in fixed.items())
            and all(colors[a] != colors[b] for a, b in edges))


def compare_future(source, original, seed, chain):
    """Compare new decisions only after production, excluding the already-saved seed event."""
    old = original['result']['run']['events']
    count = source['event_count']
    if seed['kind'] == 'terminal':
        return {'compared': False, 'reason': 'already-terminal seed', 'seed_events_recounted': 0}
    seed_matches = (count < len(old) and old[count]['kind'] == seed['kind']
                    and [old[count]['side'], old[count]['symbol']] == seed['literal'])
    archived = [{'kind': item['kind'], 'literal': [item['side'], item['symbol']]} for item in old[count + 1:]]
    new = [{'kind': item['kind'], 'literal': item['literal']} for item in chain['events']]
    first = next((i for i in range(max(len(new), len(archived)))
                  if i >= len(new) or i >= len(archived) or canonical(new[i]) != canonical(archived[i])), None)
    return {'compared': True, 'archived_start_event': count + 1,
            'seed_matches_archived_event': seed_matches, 'seed_events_recounted': 0,
            'new_events': len(new), 'archived_future_events': len(archived),
            'identical_decision_sequence': first is None, 'first_difference_index': first,
            'first_difference': None if first is None else {
                'new': new[first] if first < len(new) else None,
                'archived': archived[first] if first < len(archived) else None},
            'used_for_production': False}


def review_scope(row, saved, audit, seed, original):
    """Rebuild every scope's state arithmetic, query inventory and saved statistics."""
    same([saved['id'], saved['input_sha256']], [row['id'], digest(row)], 'new shard identity')
    chain = saved['chain']
    prefixes, joint, initial_mass, final_mass = chain_bookkeeping(chain, seed)
    raw = seed['parent']['base']['scope']['original_input']
    same(raw, original['raw_document'], 'original raw source')
    names, edges, queries, obligations = queries_and_obligations(raw, chain)
    records = audit['oracle_records']
    same([audit['id'], len(records)], [row['id'], len(queries)], 'oracle scope coverage')
    statuses = Counter()
    for query, record in zip(queries, records):
        same(record['anchors'], query, 'complete raw exact premises')
        exact = record['result']
        same(exact['input_sha256'], digest({'n': len(names), 'edges': [list(edge) for edge in edges], 'anchors': query}), 'exact input digest')
        same(exact['node_limit'], 200000, 'exact node cap')
        require(type(exact['nodes']) is int and 0 <= exact['nodes'] <= 200000, 'node telemetry')
        require(exact['status'] in ('sat', 'unsat', 'unknown'), 'exact status')
        statuses[exact['status']] += 1
        if exact['status'] == 'sat':
            require(witness_valid(len(names), edges, dict(query), exact['witness']), 'invalid raw witness')
        elif exact['status'] == 'unsat':
            require(type(exact['certificate']) is dict and exact['witness'] is None, 'missing UNSAT certificate')
        else:
            require(exact['certificate'] is None and exact['witness'] is None, 'unknown has conclusive evidence')
    counted = [{**item, 'status': records[item['oracle_index']]['result']['status']} for item in obligations]
    same(audit['obligations'], counted, 'complete phase-labelled obligations')
    actual = {(o['event_index'], o['phase']): o for o in counted if o['kind'] == 'extendibility'}
    steps = []
    for number, event in enumerate(chain['events']):
        before, after = actual[(number, 'before')], actual[(number, 'after')]
        rejected = next((o for o in counted if o['event_index'] == number and o['kind'] == 'rejection'), None)
        steps.append({'event_index': number, 'kind': event['kind'], 'literal': event['literal'],
                      'before_status': before['status'], 'after_status': after['status'],
                      'before_oracle_index': before['oracle_index'], 'after_oracle_index': after['oracle_index'],
                      'rejection_status': None if rejected is None else rejected['status'],
                      'rejection_oracle_index': None if rejected is None else rejected['oracle_index'],
                      'lost_extendibility': before['status'] == 'sat' and after['status'] == 'unsat'})
    same(audit['steps'], steps, 'step safety and first-loss evidence links')
    witnesses = []
    for number, phase, state in prefixes:
        item = actual[(number, phase)]
        exact = records[item['oracle_index']]['result']
        retained = None
        if exact['status'] == 'sat':
            colors = exact['witness']
            decoded = matrix_sets(state['relations'], len(names))
            retained = (all(c in state['domains'][i] for i, c in enumerate(colors))
                        and all((a, b) in decoded[i][j] for i, a in enumerate(colors) for j, b in enumerate(colors)))
        witnesses.append({'event_index': number, 'phase': phase, 'oracle_index': item['oracle_index'], 'retained': retained})
    same(audit['witnesses'], witnesses, 'every actual prefix witness')
    failed = sum(o['status'] != 'unknown' and o['status'] != o['expected'] for o in counted)
    unknown = sum(o['status'] == 'unknown' for o in counted)
    removed = [o for o in counted if o['kind'] in ('unary', 'pair')]
    first_lost = next((step for step in steps if step['lost_extendibility']), None)
    prefix_passed = failed == 0 and unknown == 0 and all(w['retained'] is True for w in witnesses)
    completed = chain['final_state']['status'] == 'solved'
    active = chain['initial_state']['status'] == 'underdetermined'
    summary = {'id': row['id'], 'initial_status': chain['initial_state']['status'],
               'final_status': chain['final_state']['status'], 'stop_reason': chain['stop_reason'],
               'initial_exact_status': actual[(None, 'initial')]['status'],
               'new_events': len(chain['events']), 'new_commits': sum(s['kind'] == 'commit' for s in steps),
               'new_rejections': sum(s['kind'] == 'reject' for s in steps),
               'active_start': active, 'old_terminal_start': not active,
               'new_completed_continuation': active and completed, 'completed': completed,
               'reused_seed_commits': int(seed['kind'] == 'commit'), 'reused_seed_rejections': int(seed['kind'] == 'reject'),
               'actual_prefix_obligations': len(actual), 'obligations': len(counted), 'oracle_queries': len(queries),
               'failed_obligations': failed, 'unknown_obligations': unknown,
               'unary_deletion_obligations': sum(o['kind'] == 'unary' for o in removed),
               'binary_deletion_obligations': sum(o['kind'] == 'pair' for o in removed),
               'verified_unsat_deletions': sum(o['status'] == 'unsat' for o in removed),
               'unsound_deletions': sum(o['status'] == 'sat' for o in removed),
               'retained_witnesses': sum(w['retained'] is True for w in witnesses),
               'first_lost_extendibility': first_lost, 'joint_information': joint,
               'prefix_audit_passed': prefix_passed, 'passed': prefix_passed and completed}
    same(audit['summary'], summary, 'independent scope summary')
    stage_equality = []
    for number, event in enumerate(chain['events']):
        for phase in ('trial', 'after'):
            stage = event[phase]
            structural = stage['structural_outcome']
            stage_equality.append({'event_index': number, 'phase': phase,
                                  'full_relations_equal': canonical(stage['closure']['relations']) == canonical(structural['relations']),
                                  'domains_equal': canonical(stage['domains']) == canonical(structural['domains'])})
    return summary, {'id': row['id'], 'initial_mass': initial_mass, 'final_mass': final_mass,
                     'scope_local_exact_statuses': dict(sorted(statuses.items())),
                     'parent_nogoods': len(seed['parent']['records']),
                     'structural_joint_comparisons': stage_equality,
                     'retrospective': compare_future(row['source']['source'], original, seed, chain)}


def total_summary(rows):
    """Recalculate the complete formal aggregate, retaining all completion/safety distinctions."""
    sums = ('new_events', 'new_commits', 'new_rejections', 'actual_prefix_obligations', 'obligations',
            'oracle_queries', 'failed_obligations', 'unknown_obligations', 'unary_deletion_obligations',
            'binary_deletion_obligations', 'verified_unsat_deletions', 'unsound_deletions', 'retained_witnesses',
            'reused_seed_commits', 'reused_seed_rejections')
    result = {key: sum(row[key] for row in rows) for key in sums}
    result.update(scopes=len(rows), active_starts=sum(row['active_start'] for row in rows),
                  old_terminal_starts=sum(row['old_terminal_start'] for row in rows),
                  new_completed_continuations=sum(row['new_completed_continuation'] for row in rows),
                  completed_states=sum(row['completed'] for row in rows),
                  initial_statuses=dict(sorted(Counter(row['initial_status'] for row in rows).items())),
                  final_statuses=dict(sorted(Counter(row['final_status'] for row in rows).items())),
                  stop_reasons=dict(sorted(Counter(row['stop_reason'] for row in rows).items())),
                  initial_exact_statuses=dict(sorted(Counter(row['initial_exact_status'] for row in rows).items())),
                  scopes_with_lost_extendibility=sum(row['first_lost_extendibility'] is not None for row in rows),
                  first_lost_extendibility=next(({'id': row['id'], **row['first_lost_extendibility']} for row in rows
                                                 if row['first_lost_extendibility'] is not None), None),
                  joint_information={phase: {kind: sum(item[kind] for row in rows for item in row['joint_information']
                      if item['phase'] == phase) for kind in ('unary', 'binary')} for phase in ('trial', 'after')},
                  prefix_audits_passed=all(row['prefix_audit_passed'] for row in rows),
                  passed=all(row['passed'] for row in rows), oracle_feedback=False,
                  scope='bounded new continuations from saved actual states; related development inputs')
    return result


def review():
    """Bind final artifacts and reconstruct all states, exact premises and aggregate counts."""
    checked = {}
    manifest, report, formal = (read(bind(reference(ROOT / name), checked)) for name in (MANIFEST, REPORT, CHECK))
    require(len(manifest['source_sha256']) == 341, '341 frozen sources required')
    for name, expected in manifest['source_sha256'].items():
        bind({'path': name, 'sha256': expected}, checked)
    same([report['manifest_sha256'], formal['manifest_sha256'], formal['report_sha256']],
         [checksum(ROOT / MANIFEST), checksum(ROOT / MANIFEST), checksum(ROOT / REPORT)], 'formal input bindings')
    same(formal['source_sha256'], manifest['source_sha256'], 'formal checker source binding')
    same([report['status'], formal['producer_reruns'], formal['exact_solver_reruns']], ['complete', 0, 0], 'formal completion/isolation')
    population = manifest['census']
    same(manifest['census_sha256'], digest(population), 'census hash')
    parents = {name: read(bind(population[name], checked)) for name in
               ('parent_manifest', 'parent_report', 'parent_producer', 'parent_check')}
    same(parents['parent_report']['producer'], population['parent_producer'], 'parent producer reference')
    same([parents['parent_report']['manifest_sha256'], parents['parent_check']['report_sha256']],
         [population['parent_manifest']['sha256'], population['parent_report']['sha256']], 'parent report/check bytes')
    for ref in nested_references(parents['parent_manifest']['census']):
        bind(ref, checked)
    archive = read(bind(population['archive_manifest'], checked))
    bind(population['archive_report'], checked)
    producer = read(bind(report['producer'], checked))
    same([producer['manifest_sha256'], producer['status'], producer['oracle_calls_before_checkpoint'], producer['oracle_feedback']],
         [checksum(ROOT / MANIFEST), 'complete', 0, False], 'complete producer barrier')
    rows, refs = population['scopes'], producer['checkpoints']
    same([len(rows), len(refs), len(report['audits']), producer['scopes']], [36, 36, 36, 36], 'all declared scopes')
    require(len({row['id'] for row in rows}) == 36 and len({ref['path'] for ref in refs}) == 36, 'unique scope identities')
    summaries, details, cache, elapsed = [], [], {}, 0.0
    for number, (row, ref, audit) in enumerate(zip(rows, refs, report['audits'])):
        same([row['parent_index'], row['source'], row['parent_shard']],
             [number, parents['parent_manifest']['census']['scopes'][number], parents['parent_producer']['checkpoints'][number]],
             'original parent event order')
        parent_saved = read(bind(row['parent_shard'], checked))
        same([parent_saved['id'], parent_saved['input_sha256']], [row['id'], digest(row['source'])], 'parent shard identity')
        seed = parent_saved['event']
        same(digest(seed), row['seed_step_sha256'], 'full parent event hash')
        same(initial_from_seed(seed)['status'], row['start_status'], 'retained start classification')
        saved = read(bind(ref, checked))
        require(type(saved['producer_seconds']) in (int, float) and math.isfinite(saved['producer_seconds'])
                and 0 <= saved['producer_seconds'] <= 1200, 'scope duration')
        elapsed += saved['producer_seconds']
        source = row['source']['source']
        source_path = bind(source['checkpoint'], checked)
        if source_path not in cache:
            cache[source_path] = read(source_path)
        archived = cache[source_path]
        original_record = archive['records'][source['record_index']]
        same([archived['manifest_sha256'], archived['record_sha256']],
             [population['archive_manifest']['sha256'], digest(original_record)], 'original checkpoint binding')
        original = archived['row']['runs'][source['run_index']]
        same([digest(original['raw_document']), digest(original['result']), digest(original['adapted']),
              digest(original_record['export']['geometry'])],
             [source['raw_sha256'], source['envelope_sha256'], source['adapted_sha256'], source['geometry_sha256']], 'original full sources')
        scope = seed['parent']['base']['scope']
        same([scope['geometry'], scope['adapted'], scope['source_envelope_sha256']],
             [original_record['export']['geometry'], original['adapted'], digest(original['result'])], 'original geometry/provenance')
        summary, detail = review_scope(row, saved, audit, seed, original)
        summaries.append(summary)
        details.append(detail)
        print(canonical({'independent_scope': number + 1, 'id': row['id'], 'events': summary['new_events'], 'checked': True}), flush=True)
    summary = total_summary(summaries)
    same([report['summary'], formal['summary'], report['passed'], formal['passed']],
         [summary, summary, summary['passed'], summary['passed']], 'independent complete summary')
    same(producer['new_events'], summary['new_events'], 'new production event count')
    require(summary['new_events'] <= 1584, 'loose total event cap')
    require(elapsed <= producer['producer_seconds'] + 1e-6 <= report['total_seconds'] + 2e-6, 'timing containment')
    for value in (producer['producer_seconds'], report['total_seconds']):
        require(type(value) in (int, float) and math.isfinite(value) and 0 <= value <= 3600, 'bounded run time')
    actual = [d['retrospective'] for d in details if d['retrospective']['compared']]
    comparisons = [item for d in details for item in d['structural_joint_comparisons']]
    exact_counts = Counter()
    for detail in details:
        exact_counts.update(detail['scope_local_exact_statuses'])
    for name, expected in checked.items():
        same(checksum(ROOT / name), expected, 'byte drift during review')
    return {'version': VERSION, 'script': reference(__file__), 'post_freeze_supplement': True,
            'part_of_341_formal_sources': False, 'source_count': 341,
            'inputs_checked': dict(sorted(checked.items())), 'distinct_bound_files': len(checked),
            'summary': summary, 'scope_details': details,
            'scope_local_unique_exact_statuses': dict(sorted(exact_counts.items())),
            'retrospective_comparison': {'active_sequences': len(actual),
                'identical_sequences': sum(d['identical_decision_sequence'] for d in actual),
                'seed_matches_archived_events': sum(d['seed_matches_archived_event'] for d in actual),
                'compared_new_events': sum(d['new_events'] for d in actual),
                'seed_events_recounted': 0, 'used_for_production': False},
            'structural_joint_comparison': {'stages': len(comparisons),
                'full_relations_equal': sum(c['full_relations_equal'] for c in comparisons),
                'domains_equal': sum(c['domains_equal'] for c in comparisons),
                'scope': 'Same projected-domain input and literal; not a raw-input ablation.'},
            'producer_runs': 0, 'exact_searches': 0, 'project_module_imports': 0, 'unsat_trees_reproved': 0,
            'formal_saved_check': reference(ROOT / CHECK),
            'scope': 'Independent byte/identity/state/query/SAT-witness/statistical review; formal proof replay remains separate.',
            'passed': summary['passed']}


class SupplementalSelfTests(unittest.TestCase):
    """Mechanical examples only; no actual chain generation or exact oracle calls."""

    def test_typed_json(self):
        with self.assertRaises(AssertionError):
            same(True, 1, 'type alias')

    def test_pair_and_literal_filter(self):
        self.assertEqual(pairs(1 << 1), {(1, 2)})
        self.assertEqual(deletions(['A'], [[0x8421]], [[0x8420]], {}),
                         [{'kind': 'unary', 'literals': [['A', 1]]}])
        self.assertEqual(deletions(['A'], [[0x8421]], [[0x8420]], {0: 2}), [])

    def test_raw_edges_and_witness(self):
        raw = {'sides': ['A', 'B'], 'lines': [{'kind': 'separator', 'left': 'A', 'right': 'B'},
                                             {'kind': 'bridge', 'left': 'A', 'right': 'A'}]}
        self.assertEqual(raw_problem(raw, {'A': 1}), (['A', 'B'], [(0, 1)], {0: 1}))
        self.assertTrue(witness_valid(2, [(0, 1)], {0: 1}, [1, 2]))
        self.assertFalse(witness_valid(2, [(0, 1)], {}, [1, 1]))

    def test_retrospective_skips_saved_seed_event(self):
        source = {'event_count': 0}
        old = {'result': {'run': {'events': [{'kind': 'commit', 'side': 'A', 'symbol': 1},
                                             {'kind': 'commit', 'side': 'B', 'symbol': 2}]}}}
        seed = {'kind': 'commit', 'literal': ['A', 1]}
        chain = {'events': [{'kind': 'commit', 'literal': ['B', 2]}]}
        result = compare_future(source, old, seed, chain)
        self.assertEqual((result['archived_start_event'], result['new_events']), (1, 1))
        self.assertTrue(result['identical_decision_sequence'])
        self.assertEqual(result['seed_events_recounted'], 0)

    def test_retrospective_first_difference_and_terminal(self):
        old = {'result': {'run': {'events': [{'kind': 'commit', 'side': 'A', 'symbol': 1}]}}}
        result = compare_future({'event_count': 0}, old, {'kind': 'commit', 'literal': ['A', 1]},
                                {'events': [{'kind': 'reject', 'literal': ['B', 1]}]})
        self.assertEqual(result['first_difference_index'], 0)
        self.assertFalse(result['identical_decision_sequence'])
        self.assertFalse(compare_future({'event_count': 1}, old, {'kind': 'terminal'}, {'events': []})['compared'])

    def test_state_projection(self):
        state = {'document': {'sides': ['A']}, 'relations': [[0x8421]],
                 'domains': [[1, 2, 3, 4]], 'status': 'underdetermined', 'commitments': {}}
        self.assertEqual(state_summary(state), 4)
        altered = deepcopy(state)
        altered['status'] = 'solved'
        with self.assertRaises(AssertionError):
            state_summary(altered)

    def test_reference_traversal(self):
        ref = {'path': 'x', 'sha256': '0' * 64}
        self.assertEqual(list(nested_references({'a': [ref, {'other': 2}]})), [ref])

    def test_refuses_existing_output(self):
        with tempfile.TemporaryDirectory(dir=ROOT / 'outputs') as directory:
            path = Path(directory) / 'new.json'
            write_new(path, {'first': True})
            with self.assertRaises(FileExistsError):
                write_new(path, {'changed': True})


def main():
    """Run mechanical self-tests, or inspect final artifacts after their formal check exists."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--self-test', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.self_test:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(SupplementalSelfTests)
        require(unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful(), 'self-test failure')
        return
    require(args.output is not None and not args.output.exists(), 'supply a unique new output')
    result = review()
    write_new(args.output, result)
    print(canonical({'passed': result['passed'], 'source_count': result['source_count'],
                     'bound_files': result['distinct_bound_files'],
                     'retrospective': result['retrospective_comparison'],
                     'structural_joint': result['structural_joint_comparison']}))


if __name__ == '__main__':
    main()
