"""Freeze and audit one new low-color event on every saved history prefix.

All thirty-six parent closures are reused, without selecting successful probes
or consulting old exact answers. Full seed evidence and the newly consumed
prefix are replayed; unused parent pair attempts and future phases are not
recomputed. Every new structural result is persisted before any exact search.
Saved checking replays certificates and does not execute producers or searches.
"""

from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from datetime import datetime, timezone
from itertools import combinations
from pathlib import Path
import platform
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts import quaternary_nogood_step as core
from scripts.check_quaternary_nogood_step import audit_low_color_step
from scripts.exact_extendibility_oracle import solve_exact, verify_exact_result
from scripts.validate_quaternary_scoped_nogoods import (
    canonical, checksum, digest, duration, read_report, require, same, write_new,
)

VERSION = 'quaternary-nogood-single-step-finite-audit-v1'
PROTOCOL = 'docs/QUATERNARY_NOGOOD_STEP_PROTOCOL-2026-10-09.md'
PARENT = 'outputs/quaternary-history-nogoods-manifest-2026-10-08.json.gz'
PARENT_REPORT = 'outputs/quaternary-history-nogoods-2026-10-08.json.gz'
PARENT_INDEX = PARENT_REPORT + '.producer.json.gz'
PARENT_CHECK = 'outputs/quaternary-history-nogoods-check-2026-10-08.json'
NEW_SOURCES = ('scripts/quaternary_nogood_step.py',
               'tests/test_quaternary_nogood_step.py',
               'scripts/check_quaternary_nogood_step.py',
               'tests/test_check_quaternary_nogood_step.py',
               'scripts/validate_quaternary_nogood_step.py',
               'tests/test_validate_quaternary_nogood_step.py', PROTOCOL)
RESOURCES = {'whole_soft_seconds': 3600, 'scope_soft_seconds': 1200,
             'scopes': 36, 'max_new_trials': 24, 'oracle_node_limit': 200000,
             'deadline_checks': 'between calls; no hard interruption of an individual call'}
SCOPE = ('All thirty-six 2026-10-08 frozen real-geometry prefixes, in their original '
         'order, including twelve terminal prefixes. Every active prefix receives '
         'at most one fresh chosen-side lowest-color trial. No support or success '
         'filter and no oracle feedback. Reuse complete certified parent closures, '
         'not the old unused pair attempts. Save every new event before exact '
         'queries. This is one-step development replay, not a complete new path '
         'or unseen-family validation.')


def reference(path):
    """Bind portable repository-relative artifacts to their actual saved bytes."""
    path = Path(path).resolve()
    return {'path': path.relative_to(ROOT.resolve()).as_posix(), 'sha256': checksum(path)}


def reference_path(ref):
    """Validate every declared byte input, even when its JSON is not consumed."""
    require(type(ref) is dict and set(ref) == {'path', 'sha256'}, 'reference fields')
    path = (ROOT / ref['path']).resolve()
    path.relative_to(ROOT.resolve())
    same(checksum(path), ref['sha256'], 'artifact bytes changed')
    return path


def bound_reference(ref):
    """Reject path escape and byte drift before exposing saved JSON evidence."""
    return read_report(reference_path(ref))


def sources():
    """Preserve all 327 ancestors and freeze the six new Python files and protocol."""
    old = read_report(ROOT / PARENT)['source_sha256']
    require(len(old) == 327, 'expected 327 ancestor sources')
    for name, expected in old.items():
        same(checksum(ROOT / name), expected, 'frozen source changed: ' + name)
    require(not set(old).intersection(NEW_SOURCES), 'duplicate new source')
    result = {**old, **{name: checksum(ROOT / name) for name in NEW_SOURCES}}
    require(len(result) == 334, 'expected 334 frozen sources')
    return result


def census():
    """Bind every old scope, without reading old oracle results as selection input."""
    parent, report = read_report(ROOT / PARENT), read_report(ROOT / PARENT_REPORT)
    index, checked = read_report(ROOT / PARENT_INDEX), read_report(ROOT / PARENT_CHECK)
    parent_hash = checksum(ROOT / PARENT)
    same([report['manifest_sha256'], report['status'], report['producer']],
         [parent_hash, 'complete', reference(ROOT / PARENT_INDEX)], 'parent report binding')
    same([checked['manifest_sha256'], checked['report_sha256'], checked['source_sha256']],
         [parent_hash, checksum(ROOT / PARENT_REPORT), parent['source_sha256']], 'parent check binding')
    same([index['manifest_sha256'], index['status'], index['scopes'],
          index['oracle_calls_before_checkpoint'], index['oracle_feedback']],
         [parent_hash, 'complete', 36, 0, False], 'parent complete producer barrier')
    old_rows, refs = parent['census']['scopes'], index['checkpoints']
    same(len(old_rows), 36, 'parent scope coverage')
    same(len(refs), len(old_rows), 'parent shard coverage')
    require(len({ref['path'] for ref in refs}) == len(refs), 'duplicate parent shard')
    require(len({row['id'] for row in old_rows}) == len(old_rows), 'duplicate scope identity')
    same(parent['census']['selected_indices'], [4, 6, 7, 9, 10, 11], 'parent geometry order')
    reference_path(parent['census']['archive_manifest'])
    reference_path(parent['census']['archive_report'])
    original_refs = {canonical(row['checkpoint']): row['checkpoint'] for row in old_rows}
    for ref in original_refs.values():
        reference_path(ref)
    rows = []
    for number, (old, ref) in enumerate(zip(old_rows, refs)):
        saved = bound_reference(ref)
        same([saved['id'], saved['input_sha256']], [old['id'], digest(old)], 'parent shard identity')
        seed = saved['closure']
        require(type(seed) is dict, 'a complete parent closure is required')
        same(seed['base'], saved['base'], 'seed persistent base')
        rows.append({'id': old['id'], 'parent_index': number, 'source': deepcopy(old),
                     'parent_shard': deepcopy(ref), 'seed_sha256': digest(seed),
                     'scope_sha256': seed['base']['scope']['scope_sha256']})
    # Parent flags are bound provenance, never a filter: all declared rows stay.
    return {'parent_manifest': reference(ROOT / PARENT),
            'parent_report': reference(ROOT / PARENT_REPORT),
            'parent_producer': reference(ROOT / PARENT_INDEX),
            'parent_check': reference(ROOT / PARENT_CHECK),
            'archive_manifest': deepcopy(parent['census']['archive_manifest']),
            'archive_report': deepcopy(parent['census']['archive_report']), 'scopes': rows}


def declared_counts(population):
    """State population bounds before creating even the first new trial."""
    rows = population['scopes']
    return {'scopes': len(rows),
            'geometry_records': len({r['source']['record_index'] for r in rows}),
            'scenarios': len({(r['source']['record_index'], r['source']['run_index']) for r in rows}),
            'terminal_prefixes': sum(r['source']['event_count'] == r['source']['total_events'] for r in rows),
            'active_prefixes': sum(r['source']['event_count'] < r['source']['total_events'] for r in rows)}


def environment():
    """Disclose reproducibility metadata without exposing machine-local paths."""
    return {'python': platform.python_version(), 'implementation': platform.python_implementation(),
            'system': platform.system(), 'machine': platform.machine(), 'timer': 'time.perf_counter'}


def prepare(path):
    """Freeze sources, all original scope identities and complete parent references."""
    require(not Path(path).exists(), 'manifest exists')
    population, frozen = census(), sources()
    counts = declared_counts(population)
    result = {'version': VERSION, 'source_sha256': frozen, 'census': population,
              'census_sha256': digest(population), 'counts': counts,
              'resources': deepcopy(RESOURCES), 'scope': SCOPE, 'environment': environment(),
              'new_producer_calls_before_freeze': 0, 'oracle_calls_before_freeze': 0,
              'oracle_feedback': False, 'created_at_utc': datetime.now(timezone.utc).isoformat()}
    same(frozen, sources(), 'source drift during preparation')
    write_new(path, result)
    return counts


def bound_manifest(path):
    """Recheck all byte references and the complete order-preserving declaration."""
    value, population = read_report(path), census()
    same(value['version'], VERSION, 'manifest version')
    same(value['source_sha256'], sources(), 'source drift')
    same(value['census'], population, 'complete parent census')
    same([value['census_sha256'], value['counts']],
         [digest(population), declared_counts(population)], 'population metadata')
    same([value['resources'], value['scope'], value['environment']],
         [RESOURCES, SCOPE, environment()], 'formal contract')
    same([value['new_producer_calls_before_freeze'], value['oracle_calls_before_freeze'], value['oracle_feedback']],
         [0, 0, False], 'pre-freeze ordering')
    return value


def source_case(population, row, cache=None):
    """Read original geometry/history once per immutable reference in this stage.

    Cached JSON is used only by read-only consumers. Every retrieval still
    checks current bytes, and the full census is rechecked after each stage.
    No old audit, oracle, continuation color or support field informs choice.
    """
    cache = {} if cache is None else cache
    def read(ref):
        """Cache parsing only, never byte validation or inference results."""
        path = (ROOT / ref['path']).resolve()
        path.relative_to(ROOT.resolve())
        same(checksum(path), ref['sha256'], 'cached source byte drift')
        key = (ref['path'], ref['sha256'])
        if key not in cache:
            cache[key] = bound_reference(ref)
        return cache[key]
    old = row['source']
    manifest = read(population['archive_manifest'])
    saved = read(old['checkpoint'])
    original = manifest['records'][old['record_index']]
    same([saved['manifest_sha256'], saved['record_sha256'], saved['row']['key']],
         [population['archive_manifest']['sha256'], digest(original), old['record_key']], 'original source binding')
    run = saved['row']['runs'][old['run_index']]
    geometry = original['export']['geometry']
    same([run['policy'], run['scenario'], len(run['result']['run']['events']), len(run['raw_document']['sides'])],
         ['triangle-saturation', old['scenario'], old['total_events'], old['vertices']], 'original scenario')
    same([digest(run['raw_document']), digest(run['result']), digest(run['adapted']), digest(geometry)],
         [old['raw_sha256'], old['envelope_sha256'], old['adapted_sha256'], old['geometry_sha256']], 'original full inputs')
    return {'raw': run['raw_document'], 'envelope': run['result'],
            'geometry': geometry, 'adapted': run['adapted']}


def archive_scope(case, count):
    """Independently bind an exact historical cut; do not re-prove future phases.

    This is source projection, not evidence acceptance. The separate step
    checker must replay the complete resulting prefix and consumed nogoods.
    Future data survives only as a provenance digest, not a color premise.
    """
    full = deepcopy(case['envelope'])
    for event in full['run']['events']:
        if type(event['selection'].get('priority')) is tuple:
            event['selection']['priority'] = list(event['selection']['priority'])
    require(type(count) is int and 0 <= count <= len(full['run']['events']), 'prefix event count')
    prefix = deepcopy(full)
    run = prefix['run']
    run['events'] = run['events'][:count]
    index = run['events'][-1]['after_phase'] if count else 0
    run['phases'] = run['phases'][:index + 1]
    run['final_phase'] = index
    run['choices'] = sum(event['kind'] == 'commit' for event in run['events'])
    run['rejections'] = count - run['choices']
    run['probes'] = run['probe_limit'] = count
    final = run['phases'][index]['outcome']
    for field in ('colors', 'name_states', 'domains'):
        run[field] = deepcopy(final[field])
    if final['status'] == 'underdetermined':
        run['status'] = 'incomplete'
        run['reason'] = ('decision-limit-exhausted' if run['choices'] == run['decision_limit']
                         else 'probe-limit-exhausted')
    else:
        run['status'] = final['status']
        run['reason'] = ('complete-coloring-verified' if final['status'] == 'solved'
                         else 'propagation-conflict-under-current-commitments')
    scope = {'version': 'quaternary-history-binary-nogoods-v1/scope',
             'original_input': deepcopy(case['raw']), 'prefix': prefix, 'event_count': count,
             'commitments': {e['side']: e['symbol'] for e in run['events'] if e['kind'] == 'commit'},
             'assumptions': {}, 'geometry': deepcopy(case['geometry']), 'adapted': deepcopy(case['adapted']),
             'source_envelope_sha256': digest(full)}
    scope['scope_sha256'] = digest(scope)
    return scope


def parent_seed(row):
    """Consume the saved seed closure only; old inconclusive pair attempts stay unused."""
    saved = bound_reference(row['parent_shard'])
    same([saved['id'], saved['input_sha256']], [row['id'], digest(row['source'])], 'parent shard identity')
    seed = saved['closure']
    same([digest(seed), seed['base']['scope']['scope_sha256']],
         [row['seed_sha256'], row['scope_sha256']], 'selected seed identity')
    same(saved['base'], seed['base'], 'parent persistent base')
    return seed


def structural_scope(row, case, seed):
    """Execute exactly one fresh event from a source-bound complete seed matrix."""
    started = time.perf_counter()
    expected = archive_scope(case, row['source']['event_count'])
    same(seed['base']['scope'], expected, 'seed exact archived prefix')
    event = core.take_low_color_step(seed)
    duration(time.perf_counter() - started, RESOURCES['scope_soft_seconds'], 'producer scope time')
    return {'id': row['id'], 'input_sha256': digest(row), 'event': event,
            'producer_seconds': time.perf_counter() - started}


def verify_structure(row, case, seed, saved):
    """Replay source identity, consumed seed proofs and this new event independently."""
    require(type(saved) is dict and set(saved) == {'id', 'input_sha256', 'event', 'producer_seconds'}, 'scope fields')
    same([saved['id'], saved['input_sha256']], [row['id'], digest(row)], 'scope identity')
    duration(saved['producer_seconds'], RESOURCES['scope_soft_seconds'], 'saved producer time')
    same(saved['event']['parent'], seed, 'full parent closure binding')
    expected = archive_scope(case, row['source']['event_count'])
    same(seed['base']['scope'], expected, 'consumed source prefix')
    check = audit_low_color_step(saved['event'], expected)
    require(check['passed'] is True, 'independent step evidence failed')
    return check


def raw_problem(case, commitments):
    """Build E_G(S) from original physical separators and literal commitments only."""
    raw = case['raw']
    require(not raw.get('states') and not raw.get('equal_names') and not raw.get('different_names'),
            'oracle source contains derived restrictions')
    sides = raw['sides']
    positions = {side: i for i, side in enumerate(sides)}
    edges = sorted({tuple(sorted((positions[line['left']], positions[line['right']])))
                    for line in raw['lines'] if line['kind'] == 'separator'})
    fixed = {positions[side]: color for side, color in raw.get('anchors', {}).items()}
    for side, color in commitments.items():
        require(side in positions and type(color) is int and 1 <= color <= 4, 'invalid actual literal')
        i = positions[side]
        require(i not in fixed or fixed[i] == color, 'actual commitment changes original anchor')
        fixed[i] = color
    return sides, edges, fixed


def phase_views(event):
    """Keep actual commitments separate from the one temporary trial hypothesis."""
    parent = event['parent']
    views = [('before', event['commitments_before'], parent['closure']['relations'], parent['domains'])]
    if event['kind'] != 'terminal':
        side, color = event['literal']
        trial_fixed = {**event['commitments_before'], side: color}
        views.extend((('trial', trial_fixed, event['trial']['closure']['relations'], event['trial']['domains']),
                      ('after', event['commitments_after'], event['after']['closure']['relations'], event['after']['domains'])))
    return views


def matrix_deletions(sides, baseline, final, fixed):
    """Enumerate unary and undirected pair differences under the phase's literals.

    Combinations contradicting an explicitly fixed name are automatically
    impossible and are not counted as inferred deletions. All other deletions
    get a raw-edge obligation, including inherited, structural and joint ones.
    """
    result = []
    def permits(i, color):
        return i not in fixed or fixed[i] == color
    for i, side in enumerate(sides):
        for color in range(1, 5):
            bit = 1 << (5 * (color - 1))
            if permits(i, color) and baseline[i][i] & bit and not final[i][i] & bit:
                result.append({'kind': 'unary', 'literals': [[side, color]]})
    for i, j in combinations(range(len(sides)), 2):
        for a in range(1, 5):
            for b in range(1, 5):
                bit = 1 << (4 * (a - 1) + b - 1)
                if permits(i, a) and permits(j, b) and baseline[i][j] & bit and not final[i][j] & bit:
                    result.append({'kind': 'pair', 'literals': [[sides[i], a], [sides[j], b]]})
    return result


def requested_queries(case, event):
    """Deduplicate queries while retaining every phase-labelled proof obligation."""
    queries, keys, obligations = [], {}, []
    baseline = event['parent']['base']['outcome']['relations']
    sides, edges, _ = raw_problem(case, event['commitments_before'])
    positions = {side: i for i, side in enumerate(sides)}
    def add(kind, phase, commitments, literals, expected):
        """Only original anchors, actual commitments and stated literals reach search."""
        _, _, fixed = raw_problem(case, commitments)
        for side, color in literals:
            i = positions[side]
            require(i not in fixed or fixed[i] == color, 'query contradicts fixed literal')
            fixed[i] = color
        ordered = [[i, color] for i, color in sorted(fixed.items())]
        key = canonical(ordered)
        if key not in keys:
            keys[key] = len(queries)
            queries.append(ordered)
        obligations.append({'kind': kind, 'phase': phase, 'literals': deepcopy(literals),
                            'expected': expected, 'oracle_index': keys[key]})
    add('extendibility', 'before', event['commitments_before'], [], 'sat')
    if event['kind'] == 'commit':
        add('extendibility', 'after', event['commitments_after'], [], 'sat')
    elif event['kind'] == 'reject':
        add('rejection', 'trial', event['commitments_before'], [event['literal']], 'unsat')
        add('extendibility', 'after', event['commitments_after'], [], 'sat')
    for phase, commitments, matrix, _ in phase_views(event):
        _, _, fixed = raw_problem(case, commitments)
        for deletion in matrix_deletions(sides, baseline, matrix, fixed):
            add(deletion['kind'], phase, commitments, deletion['literals'], 'unsat')
    return sides, edges, queries, obligations


def joint_information(event):
    """Measure gains beyond the standalone structural outcome under identical literals.

    These are raw matrix differences, including inherited binary information;
    they do not measure faster search, new theorems or commitment-safe colors.
    """
    result = []
    if event['kind'] == 'terminal':
        return result
    sides = event['parent']['base']['document']['sides']
    for phase in ('trial', 'after'):
        stage = event[phase]
        differences = matrix_deletions(sides, stage['structural_outcome']['relations'],
                                       stage['closure']['relations'], {})
        result.append({'phase': phase, 'unary': sum(d['kind'] == 'unary' for d in differences),
                       'binary': sum(d['kind'] == 'pair' for d in differences)})
    return result


def offline_audit(row, case, seed, saved, evidence=None, whole_deadline=None):
    """Inspect raw-edge exact certificates after all structural outputs are persisted."""
    started = time.perf_counter()
    checked = verify_structure(row, case, seed, saved)
    event = saved['event']
    sides, edges, queries, obligations = requested_queries(case, event)
    if evidence is None:
        records = []
        for anchors in queries:
            if whole_deadline is not None:
                whole_deadline()
            duration(time.perf_counter() - started, RESOURCES['scope_soft_seconds'], 'offline scope time')
            records.append({'anchors': anchors, 'result': solve_exact(len(sides), edges, dict(anchors),
                            node_limit=RESOURCES['oracle_node_limit'])})
    else:
        require(type(evidence) is dict and set(evidence) == {'id', 'oracle_records', 'obligations', 'summary'}, 'offline evidence fields')
        same(evidence['id'], row['id'], 'offline identity')
        records = evidence['oracle_records']
        same(len(records), len(queries), 'exact query coverage')
    for anchors, record in zip(queries, records):
        require(type(record) is dict and set(record) == {'anchors', 'result'}, 'exact record fields')
        same(record['anchors'], anchors, 'exact raw premises')
        same(record['result']['node_limit'], RESOURCES['oracle_node_limit'], 'exact resource bound')
        require(verify_exact_result(len(sides), edges, dict(anchors), record['result'])['passed'] is True,
                'independent exact certificate failed')
    counted = [{**item, 'status': records[item['oracle_index']]['result']['status']} for item in obligations]
    before = counted[0]['status']
    after = next((item['status'] for item in counted if item['kind'] == 'extendibility' and item['phase'] == 'after'), before)
    deletion_items = [item for item in counted if item['kind'] in ('unary', 'pair')]
    # A raw SAT witness must satisfy the entire retained matrix, not just its
    # diagonal domains. This catches loss of joint constraints in either view.
    retained = []
    for phase, _, matrix, domains in phase_views(event):
        if phase == 'trial':
            continue
        index = next((item['oracle_index'] for item in counted
                      if item['kind'] == 'extendibility' and item['phase'] == phase), None)
        if index is None or records[index]['result']['status'] != 'sat':
            retained.append({'phase': phase, 'retained': None})
        else:
            witness = records[index]['result']['witness']
            ok = (all(color in domains[i] for i, color in enumerate(witness))
                  and all(matrix[i][j] & (1 << (4 * (a - 1) + b - 1))
                          for i, a in enumerate(witness) for j, b in enumerate(witness)))
            retained.append({'phase': phase, 'retained': ok})
    unknown = sum(item['status'] == 'unknown' for item in counted)
    failures = sum(item['status'] != 'unknown' and item['status'] != item['expected'] for item in counted)
    summary = {'id': row['id'], 'kind': event['kind'], 'literal': deepcopy(event['literal']),
               'before_status': before, 'after_status': after, 'final_status': checked['status'],
               'new_trials': int(event['kind'] != 'terminal'), 'new_commits': int(event['kind'] == 'commit'),
               'new_rejections': int(event['kind'] == 'reject'),
               'lost_extendibility': before == 'sat' and after == 'unsat',
               'obligations': len(counted), 'oracle_queries': len(queries),
               'unknown_obligations': unknown, 'failed_obligations': failures,
               'unary_deletion_obligations': sum(item['kind'] == 'unary' for item in deletion_items),
               'binary_deletion_obligations': sum(item['kind'] == 'pair' for item in deletion_items),
               'verified_unsat_deletions': sum(item['status'] == 'unsat' for item in deletion_items),
               'unsound_deletions': sum(item['status'] == 'sat' for item in deletion_items),
               'joint_information': joint_information(event), 'witnesses': retained,
               'passed': failures == 0 and unknown == 0 and all(item['retained'] is True for item in retained)}
    result = {'id': row['id'], 'oracle_records': records, 'obligations': counted, 'summary': summary}
    if evidence is not None:
        same(evidence, result, 'recomputed complete offline evidence')
    else:
        duration(time.perf_counter() - started, RESOURCES['scope_soft_seconds'], 'offline scope time')
        if whole_deadline is not None:
            whole_deadline()
    return result


def summarize(audits):
    """Separate event safety, repeated obligations and unique per-scope searches."""
    rows = [item['summary'] for item in audits]
    sums = ('new_trials', 'new_commits', 'new_rejections', 'obligations', 'oracle_queries',
            'unknown_obligations', 'failed_obligations', 'unary_deletion_obligations',
            'binary_deletion_obligations', 'verified_unsat_deletions', 'unsound_deletions')
    result = {key: sum(row[key] for row in rows) for key in sums}
    result.update(scopes=len(rows), events=dict(sorted(Counter(row['kind'] for row in rows).items())),
                  before_statuses=dict(sorted(Counter(row['before_status'] for row in rows).items())),
                  after_statuses=dict(sorted(Counter(row['after_status'] for row in rows).items())),
                  final_statuses=dict(sorted(Counter(row['final_status'] for row in rows).items())),
                  lost_extendibility=sum(row['lost_extendibility'] for row in rows),
                  retained_witnesses=sum(w['retained'] is True for row in rows for w in row['witnesses']),
                  joint_information={phase: {kind: sum(item[kind] for row in rows for item in row['joint_information']
                       if item['phase'] == phase) for kind in ('unary', 'binary')} for phase in ('trial', 'after')},
                  passed=all(row['passed'] for row in rows), oracle_feedback=False,
                  complete_new_paths=0, scope='one new event per archived prefix; correlated development replays')
    return result


def execute(manifest_path, report_path):
    """Persist all complete events and a barrier before the first exact query."""
    manifest, report_path = bound_manifest(manifest_path), Path(report_path)
    require(not report_path.exists(), 'report exists')
    index_path = report_path.with_name(report_path.name + '.producer.json.gz')
    directory = report_path.with_name(report_path.name + '.producer')
    require(not index_path.exists() and not directory.exists(), 'producer artifacts exist')
    started, refs, audits, trials, cache = time.perf_counter(), [], [], 0, {}
    directory.mkdir(parents=True)
    def whole_deadline():
        """A soft-limit breach is an incomplete run, never UNSAT or a pass."""
        duration(time.perf_counter() - started, RESOURCES['whole_soft_seconds'], 'whole resource limit: incomplete')
    try:
        for number, row in enumerate(manifest['census']['scopes']):
            whole_deadline()
            saved = structural_scope(row, source_case(manifest['census'], row, cache), parent_seed(row))
            trials += saved['event']['kind'] != 'terminal'
            require(trials <= RESOURCES['max_new_trials'], 'new trial limit')
            whole_deadline()
            path = directory / ('%03d.json.gz' % number)
            write_new(path, saved)
            refs.append(reference(path))
            print(canonical({'producer_scope': number + 1, 'id': row['id'],
                             'event': saved['event']['kind'], 'literal': saved['event']['literal']}), flush=True)
        same(manifest['source_sha256'], sources(), 'source drift after production')
        same(manifest['census'], census(), 'parent drift after production')
        producer = {'version': VERSION, 'manifest_sha256': checksum(manifest_path), 'status': 'complete',
                    'checkpoints': refs, 'scopes': len(refs), 'new_trials': trials,
                    'oracle_calls_before_checkpoint': 0, 'oracle_feedback': False,
                    'producer_seconds': time.perf_counter() - started}
        write_new(index_path, producer)
        # The complete persisted producer index is the phase barrier. All
        # independent searches start here, after every choice has been saved.
        for number, (row, ref) in enumerate(zip(manifest['census']['scopes'], refs)):
            whole_deadline()
            audited = offline_audit(row, source_case(manifest['census'], row, cache), parent_seed(row),
                                    bound_reference(ref), whole_deadline=whole_deadline)
            audits.append(audited)
            print(canonical({'offline_scope': number + 1, 'id': row['id'],
                             'queries': audited['summary']['oracle_queries'],
                             'passed': audited['summary']['passed']}), flush=True)
        whole_deadline()
        same(manifest['source_sha256'], sources(), 'source drift after offline stage')
        same(manifest['census'], census(), 'parent drift after offline stage')
        summary = summarize(audits)
        result = {'version': VERSION, 'manifest_sha256': checksum(manifest_path), 'status': 'complete',
                  'producer': reference(index_path), 'passed': summary['passed'], 'audits': audits,
                  'summary': summary, 'total_seconds': time.perf_counter() - started}
        write_new(report_path, result)
        return summary
    except (Exception, KeyboardInterrupt) as error:
        write_new(report_path, {'version': VERSION, 'manifest_sha256': checksum(manifest_path),
                  'status': 'incomplete', 'passed': False, 'completed_producer_scopes': len(refs),
                  'checkpoints': refs, 'completed_offline_scopes': len(audits), 'audits': audits,
                  'reason': type(error).__name__ + ': ' + str(error)})
        raise


def check(manifest_path, report_path, output_path):
    """Reconstruct every saved event and exact obligation, with zero producer/search reruns."""
    require(not Path(output_path).exists(), 'check report exists')
    manifest, report = bound_manifest(manifest_path), read_report(report_path)
    same([report['version'], report['manifest_sha256'], report['status']],
         [VERSION, checksum(manifest_path), 'complete'], 'report binding')
    producer = bound_reference(report['producer'])
    rows = manifest['census']['scopes']
    same([producer['version'], producer['manifest_sha256'], producer['status'], producer['scopes'],
          producer['oracle_calls_before_checkpoint'], producer['oracle_feedback']],
         [VERSION, checksum(manifest_path), 'complete', len(rows), 0, False], 'producer phase barrier')
    refs = producer['checkpoints']
    same(len(refs), len(rows), 'complete producer coverage')
    same(len(report['audits']), len(rows), 'complete offline coverage')
    require(len({ref['path'] for ref in refs}) == len(refs), 'duplicate new checkpoint')
    duration(producer['producer_seconds'], RESOURCES['whole_soft_seconds'], 'producer elapsed time')
    duration(report['total_seconds'], RESOURCES['whole_soft_seconds'], 'whole elapsed time')
    require(producer['producer_seconds'] <= report['total_seconds'] + 1e-6, 'producer longer than whole run')
    audits, cache, trials, scope_seconds = [], {}, 0, 0.0
    for number, (row, ref, evidence) in enumerate(zip(rows, refs, report['audits'])):
        saved = bound_reference(ref)
        trials += saved['event']['kind'] != 'terminal'
        scope_seconds += saved['producer_seconds']
        audits.append(offline_audit(row, source_case(manifest['census'], row, cache), parent_seed(row), saved, evidence))
        print(canonical({'checked_scope': number + 1, 'id': row['id'],
                         'passed': audits[-1]['summary']['passed']}), flush=True)
    same(producer['new_trials'], trials, 'trial count')
    require(trials <= RESOURCES['max_new_trials'], 'trial bound')
    require(scope_seconds <= producer['producer_seconds'] + 1e-6, 'scope times exceed producer time')
    summary = summarize(audits)
    same([report['summary'], report['passed']], [summary, summary['passed']], 'independent full summary')
    same(manifest['source_sha256'], sources(), 'source drift during saved check')
    same(manifest['census'], census(), 'parent drift during saved check')
    result = {'version': VERSION, 'manifest_sha256': checksum(manifest_path),
              'report_sha256': checksum(report_path), 'source_sha256': manifest['source_sha256'],
              'evidence_checked': True, 'passed': summary['passed'], 'summary': summary,
              'producer_reruns': 0, 'exact_solver_reruns': 0,
              'oracle_evidence': 'original separator edges plus raw anchors, actual commitments, and phase-labelled literals'}
    write_new(output_path, result)
    return result


def main():
    """Expose exclusive source-freeze, one-step run and independent saved-check commands."""
    parser = ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    prepare_parser = commands.add_parser('prepare')
    prepare_parser.add_argument('--output', type=Path, required=True)
    run_parser = commands.add_parser('run')
    run_parser.add_argument('--manifest', type=Path, required=True)
    run_parser.add_argument('--output', type=Path, required=True)
    check_parser = commands.add_parser('check')
    check_parser.add_argument('--manifest', type=Path, required=True)
    check_parser.add_argument('--report', type=Path, required=True)
    check_parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = (prepare(args.output) if args.command == 'prepare' else execute(args.manifest, args.output)
              if args.command == 'run' else check(args.manifest, args.report, args.output))
    print(canonical(result))


if __name__ == '__main__':
    main()
