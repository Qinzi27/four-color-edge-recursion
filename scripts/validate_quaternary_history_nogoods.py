"""Freeze and audit binary-nogood closure on archived actual naming prefixes.

The target policy uses only the currently scheduled unresolved side and its
current relation matrix. All structural records are saved before exact queries
begin. Saved checking replays certificates, never the producer or exact solver.
These are development replays of related archived drawings, not new graph-family
validation, new color commitments, or a proof of global extendibility.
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

from fourcolor.global_restart import current_segments
from fourcolor.level_sides import level_metadata
from fourcolor.whole_lines import build_whole_lines
from scripts import quaternary_history_nogoods as core
from scripts.audit_quaternary_low_color import _selection
from scripts.exact_extendibility_oracle import solve_exact, verify_exact_result
from scripts.validate_quaternary_scoped_nogoods import (
    canonical, checksum, digest, duration, read_report, require, same, write_new,
)

VERSION = 'quaternary-history-nogoods-finite-audit-v1'
PROTOCOL = 'docs/QUATERNARY_HISTORY_NOGOODS_PROTOCOL-2026-10-08.md'
PARENT = 'outputs/quaternary-scoped-nogoods-manifest-2026-10-04.json.gz'
ARCHIVE_MANIFEST = 'outputs/quaternary-triangle-saturation-manifest-2026-10-01.json.gz'
ARCHIVE_REPORT = 'outputs/quaternary-triangle-saturation-2026-10-01.json.gz'
NEW_SOURCES = ('scripts/quaternary_nogood_closure.py',
               'tests/test_quaternary_nogood_closure.py',
               'scripts/quaternary_history_nogoods.py',
               'tests/test_quaternary_history_nogoods.py',
               'scripts/validate_quaternary_history_nogoods.py',
               'tests/test_validate_quaternary_history_nogoods.py', PROTOCOL)
RESOURCES = {'whole_soft_seconds': 3600, 'scope_soft_seconds': 1200,
             'max_geometry_records': 6, 'max_vertices': 12,
             'max_pairs_per_scope': 32, 'max_conditional_calls': 1152,
             'oracle_node_limit': 200000,
             'deadline_checks': 'between calls; no hard interruption of an individual call'}
SCOPE = ('First six ready geometry records with at most twelve sides, in the '
         '2026-10-01 archive order; all triangle-saturation scenarios; unique '
         'event counts [0, floor(length/2), length]. No success/support filter, '
         'no randomness, no color or graph quotient. Pair targets are current '
         'matrix-allowed unresolved pairs incident on the current scheduled '
         'side, ordered by its increasing color, other input-side index, other '
         'increasing color; at most 32 per scope. Frozen geometric scheduling '
         'helpers are shared, while exact auditing uses original edges only. '
         'No oracle feedback or new production color commitment.')


def reference(path):
    """Keep portable repository-relative byte bindings, including full shards."""
    path = Path(path).resolve()
    return {'path': path.relative_to(ROOT.resolve()).as_posix(), 'sha256': checksum(path)}


def bound_reference(ref):
    """Reject path escapes and changed bytes before consuming saved evidence."""
    require(type(ref) is dict and set(ref) == {'path', 'sha256'}, 'reference fields')
    path = (ROOT / ref['path']).resolve()
    path.relative_to(ROOT.resolve())
    same(checksum(path), ref['sha256'], 'artifact bytes differ')
    return read_report(path)


def sources():
    """Preserve all 320 ancestors exactly and freeze seven new source files."""
    old = read_report(ROOT / PARENT)['source_sha256']
    require(len(old) == 320, 'expected 320 ancestor sources')
    for name, expected in old.items():
        same(checksum(ROOT / name), expected, 'frozen source changed: ' + name)
    require(not set(old).intersection(NEW_SOURCES), 'new source duplicates ancestor')
    result = {**old, **{name: checksum(ROOT / name) for name in NEW_SOURCES}}
    require(len(result) == 327, 'expected 327 frozen sources')
    return result


def census():
    """Select by archive order and size only, without running any inference.

    Full checkpoint bytes are bound, but old oracle/audit/support fields are not
    read to determine eligibility, prefixes, target pairs, or any new result.
    Selection stops after six records; the uninspected tail is explicit.
    """
    manifest, report = read_report(ROOT / ARCHIVE_MANIFEST), read_report(ROOT / ARCHIVE_REPORT)
    manifest_hash = checksum(ROOT / ARCHIVE_MANIFEST)
    same(report['manifest_sha256'], manifest_hash, 'source archive manifest binding')
    same(len(manifest['records']), len(report['checkpoints']), 'archive coverage')
    selected, rows, inspected = [], [], []
    for number, (record, ref) in enumerate(zip(manifest['records'], report['checkpoints'])):
        saved = bound_reference(ref)
        same([saved['manifest_sha256'], saved['record_sha256']],
             [manifest_hash, digest(record)], 'source checkpoint input binding')
        row = saved['row']
        same([row['key'], row['eligibility']], [record['key'], record['eligibility']], 'source row identity')
        item = {'index': number, 'key': record['key'], 'checkpoint': ref}
        if record['original']['kind'] != 'geometry':
            item['reason'] = 'not_geometry'
        elif record['eligibility'] != 'ready':
            item['reason'] = record['eligibility']
        else:
            runs = [(i, run) for i, run in enumerate(row['runs'])
                    if run['policy'] == 'triangle-saturation']
            require(bool(runs), 'ready geometry lacks triangle scenarios')
            sizes = [len(run['raw_document']['sides']) for _, run in runs]
            item['sizes'] = sizes
            if max(sizes) > RESOURCES['max_vertices']:
                item['reason'] = 'vertex_bound'
            else:
                item['reason'] = 'selected'
                selected.append(number)
                for run_index, run in runs:
                    events = run['result']['run']['events']
                    for count in dict.fromkeys((0, len(events) // 2, len(events))):
                        rows.append({'id': '%03d-run%d-prefix%d' % (number, run_index, count),
                                     'record_index': number, 'record_key': record['key'],
                                     'checkpoint': deepcopy(ref), 'run_index': run_index,
                                     'scenario': run['scenario'], 'event_count': count,
                                     'total_events': len(events), 'vertices': len(run['raw_document']['sides']),
                                     'raw_sha256': digest(run['raw_document']),
                                     'envelope_sha256': digest(run['result']),
                                     'adapted_sha256': digest(run['adapted']),
                                     'geometry_sha256': digest(record['export']['geometry'])})
        inspected.append(item)
        if len(selected) == RESOURCES['max_geometry_records']:
            break
    require(len(selected) == RESOURCES['max_geometry_records'], 'insufficient eligible archive geometry')
    same(selected, [4, 6, 7, 9, 10, 11], 'declared geometry indices')
    require(len(rows) == 36 and len({(r['record_index'], r['run_index']) for r in rows}) == 12,
            'declared twelve scenarios and thirty-six prefixes')
    require(all(row['vertices'] == 11 for row in rows), 'declared eleven-side records')
    for number in selected:
        group = [row for row in rows if row['record_index'] == number]
        same([(r['scenario'], r['event_count'], r['total_events']) for r in group],
             [('one-bounded-anchor', n, 7) for n in (0, 3, 7)] +
             [('legacy-frame-anchors', n, 6) for n in (0, 3, 6)], 'declared scenario prefix counts')
    return {'archive_manifest': reference(ROOT / ARCHIVE_MANIFEST),
            'archive_report': reference(ROOT / ARCHIVE_REPORT),
            'archive_records': len(manifest['records']), 'selected_indices': selected,
            'inspected': inspected, 'uninspected_indices': list(range(len(inspected), len(manifest['records']))),
            'scopes': rows}


def declared_counts(population):
    """Describe the exact prefix population before any new structural calls."""
    rows = population['scopes']
    return {'geometry_records': len(population['selected_indices']), 'scopes': len(rows),
            'scenarios': len({(r['record_index'], r['run_index']) for r in rows}),
            'max_vertices': max(r['vertices'] for r in rows),
            'terminal_prefixes': sum(r['event_count'] == r['total_events'] for r in rows),
            'inspected_records': len(population['inspected']),
            'uninspected_records': len(population['uninspected_indices'])}


def environment():
    """Disclose runtime metadata without private machine paths."""
    return {'python': platform.python_version(), 'implementation': platform.python_implementation(),
            'system': platform.system(), 'machine': platform.machine(), 'timer': 'time.perf_counter'}


def prepare(path):
    """Freeze sources and all selected archive bytes before formal pair calls."""
    require(not Path(path).exists(), 'manifest exists')
    population, frozen = census(), sources()
    result = {'version': VERSION, 'source_sha256': frozen,
              'parent_manifest_sha256': checksum(ROOT / PARENT), 'census': population,
              'census_sha256': digest(population), 'counts': declared_counts(population),
              'resources': RESOURCES, 'scope': SCOPE, 'environment': environment(),
              'new_producer_calls_before_freeze': 0, 'oracle_calls_before_freeze': 0,
              'oracle_feedback': False, 'created_at_utc': datetime.now(timezone.utc).isoformat()}
    same(frozen, sources(), 'source drift during freeze')
    write_new(path, result)
    return result['counts']


def bound_manifest(path):
    """Recompute the complete declaration and source/archival byte bindings."""
    value = read_report(path)
    population = census()
    same(value['version'], VERSION, 'manifest version')
    same(value['source_sha256'], sources(), 'source drift')
    same(value['parent_manifest_sha256'], checksum(ROOT / PARENT), 'parent bytes')
    same(value['census'], population, 'full census')
    same([value['census_sha256'], value['counts']], [digest(population), declared_counts(population)], 'population metadata')
    same([value['resources'], value['scope'], value['environment']], [RESOURCES, SCOPE, environment()], 'formal contract')
    same([value['new_producer_calls_before_freeze'], value['oracle_calls_before_freeze'], value['oracle_feedback']],
         [0, 0, False], 'freeze ordering')
    return value


def source_case(row):
    """Reopen the complete original archived scenario, without consulting audits."""
    saved = bound_reference(row['checkpoint'])
    manifest = read_report(ROOT / ARCHIVE_MANIFEST)
    record = manifest['records'][row['record_index']]
    same([saved['manifest_sha256'], saved['record_sha256'], saved['row']['key']],
         [checksum(ROOT / ARCHIVE_MANIFEST), digest(record), row['record_key']], 'selected source binding')
    run = saved['row']['runs'][row['run_index']]
    geometry = record['export']['geometry']
    same([run['policy'], run['scenario'], len(run['result']['run']['events']), len(run['raw_document']['sides'])],
         ['triangle-saturation', row['scenario'], row['total_events'], row['vertices']], 'selected scenario')
    same([digest(run['raw_document']), digest(run['result']), digest(run['adapted']), digest(geometry)],
         [row['raw_sha256'], row['envelope_sha256'], row['adapted_sha256'], row['geometry_sha256']], 'selected inputs')
    return {'raw': run['raw_document'], 'envelope': run['result'], 'geometry': geometry, 'adapted': run['adapted']}


def case_scope(row, case):
    """Discharge history derivations and retain only the requested actual prefix."""
    return core.make_history_scope(case['raw'], case['envelope'], row['event_count'],
                                   geometry=case['geometry'], adapted=case['adapted'])


def select_pairs(base):
    """Derive current low-color incident pairs independently of future events.

    The scheduler is the existing shared geometric convention, not an oracle.
    Pair orientation remains original input order even when the scheduled side
    is the second endpoint; ordering priority follows the scheduled color.
    """
    sides, outcome = base['document']['sides'], base['outcome']
    if outcome['status'] != 'underdetermined':
        return {'next_side': None, 'selection': None, 'available_pairs': 0, 'truncated': False, 'pairs': []}
    context = None
    geometry = base['scope']['geometry']
    if geometry is not None:
        model = build_whole_lines(geometry)
        context = model, current_segments(model), level_metadata(model)
    selected, selection = _selection(sides, outcome['domains'], context)
    anchors, items = base['document'].get('anchors', {}), []
    for i, j in combinations(range(len(sides)), 2):
        if selected not in (i, j) or any(sides[k] in anchors or len(outcome['domains'][k]) < 2 for k in (i, j)):
            continue
        other = j if selected == i else i
        for a in outcome['domains'][i]:
            for b in outcome['domains'][j]:
                if outcome['relations'][i][j] & (1 << (4 * (a - 1) + b - 1)):
                    priority = (a, other, b) if selected == i else (b, other, a)
                    items.append((priority, [[sides[i], a], [sides[j], b]]))
    items.sort(key=lambda item: item[0])
    pairs = [pair for _, pair in items[:RESOURCES['max_pairs_per_scope']]]
    return {'next_side': sides[selected], 'selection': selection,
            'available_pairs': len(items), 'truncated': len(items) > len(pairs), 'pairs': pairs}


def structural_scope(row, case, whole_deadline=None):
    """Produce one complete scope record using no exact coloring answers."""
    started = time.perf_counter()
    scope = case_scope(row, case)
    base = core.prepare_history_base(scope)
    selection = select_pairs(base)
    all_pairs = core.history_candidate_pairs(base) if base['outcome']['status'] != 'conflict' else []
    require(all(pair in all_pairs for pair in selection['pairs']), 'target is not a structural candidate')
    probes = []
    for pair in selection['pairs']:
        if whole_deadline is not None:
            whole_deadline()
        duration(time.perf_counter() - started, RESOURCES['scope_soft_seconds'], 'scope resource limit: incomplete')
        probes.append(core.probe_history_pair(base, pair))
    learned = [probe for probe in probes if probe['status'] == 'learned']
    closure = core.propagate_history_nogoods(base, learned) if base['outcome']['status'] != 'conflict' else None
    duration(time.perf_counter() - started, RESOURCES['scope_soft_seconds'], 'scope resource limit: incomplete')
    return {'id': row['id'], 'input_sha256': digest(row), 'base': base, 'selection': selection,
            'probes': probes, 'closure': closure, 'producer_seconds': time.perf_counter() - started}


def verify_structure(row, case, saved):
    """Bind prefix, target coverage, complete refutations, and relation closure."""
    require(set(saved) == {'id', 'input_sha256', 'base', 'selection', 'probes', 'closure', 'producer_seconds'}, 'scope record fields')
    same([saved['id'], saved['input_sha256']], [row['id'], digest(row)], 'scope record identity')
    duration(saved['producer_seconds'], RESOURCES['scope_soft_seconds'], 'scope duration')
    scope = case_scope(row, case)
    same(saved['base']['scope'], scope, 'selected actual-prefix scope')
    core._base(saved['base'])
    expected = select_pairs(saved['base'])
    same(saved['selection'], expected, 'complete current-state target census')
    same(len(saved['probes']), len(expected['pairs']), 'selected target coverage')
    learned = []
    for pair, probe in zip(expected['pairs'], saved['probes']):
        same([probe['pair'], probe['base']], [pair, saved['base']], 'probe binding and order')
        require(core.verify_history_probe(probe, scope)['passed'] is True, 'pair certificate failed')
        if probe['status'] == 'learned':
            learned.append(probe)
    if saved['base']['outcome']['status'] == 'conflict':
        same([saved['closure'], learned], [None, []], 'preexisting conflict cannot learn')
    else:
        same([saved['closure']['base'], saved['closure']['records']], [saved['base'], learned], 'exact closure input')
        require(core.audit_history_nogoods(saved['closure'], scope)['passed'] is True, 'closure certificate failed')
    return {'pairs': len(expected['pairs']), 'learned': len(learned), 'truncated': expected['truncated']}


def deletion_obligations(saved):
    """List every new unary and unordered binary deletion, including cascades."""
    base, closed = saved['base']['outcome'], saved['closure']
    result = [{'kind': 'base', 'literals': []}]
    if closed is None:
        return result
    sides, matrix = saved['base']['document']['sides'], closed['closure']['relations']
    require(all(matrix[i][j] & ~base['relations'][i][j] == 0
                for i in range(len(sides)) for j in range(len(sides))), 'closure added unsupported pairs')
    for i, side in enumerate(sides):
        require(set(closed['domains'][i]).issubset(base['domains'][i]), 'closure added unary candidate')
        for color in base['domains'][i]:
            if color not in closed['domains'][i]:
                result.append({'kind': 'unary', 'literals': [[side, color]]})
    for i, j in combinations(range(len(sides)), 2):
        removed = base['relations'][i][j] & ~matrix[i][j]
        for a in range(1, 5):
            for b in range(1, 5):
                if removed & (1 << (4 * (a - 1) + b - 1)):
                    result.append({'kind': 'pair', 'literals': [[sides[i], a], [sides[j], b]]})
    return result


def raw_problem(case, saved):
    """Use original separator edges and literal initial/actual commitments only."""
    raw = case['raw']
    require(not raw.get('states') and not raw.get('equal_names') and 'different_names' not in raw,
            'raw oracle source cannot contain derived restrictions')
    sides = raw['sides']
    index = {side: i for i, side in enumerate(sides)}
    edges = sorted({tuple(sorted((index[line['left']], index[line['right']])))
                    for line in raw['lines'] if line['kind'] == 'separator'})
    anchors = {index[side]: color for side, color in raw.get('anchors', {}).items()}
    for side, color in saved['base']['scope']['commitments'].items():
        require(index[side] not in anchors or anchors[index[side]] == color, 'actual commitment overwrote raw anchor')
        anchors[index[side]] = color
    return sides, edges, anchors


def requested_queries(case, saved):
    """Deduplicate exact obligations without importing producer-derived premises."""
    sides, edges, anchors = raw_problem(case, saved)
    index = {side: i for i, side in enumerate(sides)}
    queries, by_key, obligations = [], {}, []
    for obligation in deletion_obligations(saved):
        fixed = dict(anchors)
        # Every tested deletion was previously allowed by an anchor-respecting
        # base; disagreement here indicates corrupted provenance or a defect.
        for side, color in obligation['literals']:
            vertex = index[side]
            require(vertex not in fixed or fixed[vertex] == color, 'deletion contradicts an already fixed literal')
            fixed[vertex] = color
        ordered = [[vertex, color] for vertex, color in sorted(fixed.items())]
        key = canonical(ordered)
        if key not in by_key:
            by_key[key] = len(queries)
            queries.append(ordered)
        obligations.append({**obligation, 'oracle_index': by_key[key]})
    return sides, edges, queries, obligations


def continuation(case, row, saved):
    """Inspect the archived next literal only after targets/results are fixed.

    Retaining that literal in the projected domain does not prove extendibility
    or replay a new production decision. Rejected trials are labelled separately.
    """
    events = case['envelope']['run']['events']
    if row['event_count'] == len(events):
        return None
    event = events[row['event_count']]
    i = case['raw']['sides'].index(event['side'])
    domains = saved['closure']['domains'] if saved['closure'] is not None else saved['base']['outcome']['domains']
    return {'kind': event['kind'], 'side': event['side'], 'symbol': event['symbol'],
            'retained_in_domain': event['symbol'] in domains[i],
            'claim': 'archived literal inspection only; no new color commitment'}


def offline_audit(row, case, saved, evidence=None, whole_deadline=None):
    """Solve only after the producer barrier; saved mode verifies without solving."""
    started = time.perf_counter()
    structural = verify_structure(row, case, saved)
    sides, edges, queries, obligations = requested_queries(case, saved)
    if evidence is None:
        records = []
        for anchors in queries:
            if whole_deadline is not None:
                whole_deadline()
            duration(time.perf_counter() - started, RESOURCES['scope_soft_seconds'], 'offline scope resource limit: incomplete')
            records.append({'anchors': anchors, 'result': solve_exact(len(sides), edges, dict(anchors),
                            node_limit=RESOURCES['oracle_node_limit'])})
    else:
        require(set(evidence) == {'id', 'oracle_records', 'obligations', 'summary'}, 'offline evidence fields')
        same(evidence['id'], row['id'], 'offline scope identity')
        records = evidence['oracle_records']
        same(len(records), len(queries), 'exact query coverage')
    for anchors, record in zip(queries, records):
        require(set(record) == {'anchors', 'result'}, 'oracle record fields')
        same(record['anchors'], anchors, 'oracle raw premises')
        same(record['result']['node_limit'], RESOURCES['oracle_node_limit'], 'oracle resource declaration')
        require(verify_exact_result(len(sides), edges, dict(anchors), record['result'])['passed'] is True,
                'independent raw-edge certificate failed')
    counted = []
    for item in obligations:
        counted.append({**item, 'status': records[item['oracle_index']]['result']['status']})
    base_status = counted[0]['status']
    deleted = counted[1:]
    unsound = sum(item['status'] == 'sat' for item in deleted)
    unknown = sum(item['status'] == 'unknown' for item in counted)
    closed = saved['closure']
    witness_retained = None
    if base_status == 'sat':
        witness = records[counted[0]['oracle_index']]['result']['witness']
        outcome = closed if closed is not None else saved['base']['outcome']
        matrix = closed['closure']['relations'] if closed is not None else outcome['relations']
        witness_retained = (outcome.get('status') != 'conflict'
                            and all(c in outcome['domains'][i] for i, c in enumerate(witness))
                            and all(matrix[i][j] & (1 << (4 * (a - 1) + b - 1))
                                    for i, a in enumerate(witness) for j, b in enumerate(witness)))
    summary = {'id': row['id'], **structural, 'base_status': base_status,
               'base_propagation_status': saved['base']['outcome']['status'],
               'closure_status': closed['status'] if closed is not None else 'preexisting_conflict',
               'new_unary_deletions': sum(item['kind'] == 'unary' for item in deleted),
               'new_binary_deletions': sum(item['kind'] == 'pair' for item in deleted),
               'unsound_deletion_obligations': unsound, 'unknown_obligations': unknown,
               'verified_unsat_deletions': sum(item['status'] == 'unsat' for item in deleted),
               'base_witness_retained': witness_retained,
               'oracle_queries': len(queries), 'continuation': continuation(case, row, saved),
               'passed': base_status == 'sat' and witness_retained is True and unsound == 0 and unknown == 0}
    result = {'id': row['id'], 'oracle_records': records, 'obligations': counted, 'summary': summary}
    if evidence is not None:
        same(evidence, result, 'full independently recomputed offline evidence')
    else:
        if whole_deadline is not None:
            whole_deadline()
        duration(time.perf_counter() - started, RESOURCES['scope_soft_seconds'], 'offline scope resource limit: incomplete')
    return result


def summarize(audits):
    """Separate sound deletions, unknowns, archived compatibility and new choices."""
    rows = [row['summary'] for row in audits]
    sums = ('pairs', 'learned', 'new_unary_deletions', 'new_binary_deletions',
            'unsound_deletion_obligations', 'unknown_obligations', 'verified_unsat_deletions', 'oracle_queries')
    result = {key: sum(row[key] for row in rows) for key in sums}
    continuations = [row['continuation'] for row in rows if row['continuation'] is not None]
    result.update(scopes=len(rows), scopes_with_learning=sum(row['learned'] > 0 for row in rows),
                  truncated_scopes=sum(row['truncated'] for row in rows),
                  base_statuses=dict(sorted(Counter(row['base_status'] for row in rows).items())),
                  closure_statuses=dict(sorted(Counter(row['closure_status'] for row in rows).items())),
                  archived_next_literals=len(continuations),
                  archived_next_commits=len([x for x in continuations if x['kind'] == 'commit']),
                  archived_next_commits_retained=sum(x['kind'] == 'commit' and x['retained_in_domain'] for x in continuations),
                  base_witnesses_retained=sum(row['base_witness_retained'] is True for row in rows),
                  passed=all(row['passed'] for row in rows), oracle_feedback=False,
                  production_color_commits=0, structural_conditional_calls=result['pairs'])
    return result


def execute(manifest_path, report_path):
    """Save every structural scope and the complete index before any exact query."""
    manifest, report_path = bound_manifest(manifest_path), Path(report_path)
    require(not report_path.exists(), 'report exists')
    producer_path = report_path.with_name(report_path.name + '.producer.json.gz')
    shard_dir = report_path.with_name(report_path.name + '.producer')
    require(not producer_path.exists() and not shard_dir.exists(), 'producer outputs exist')
    started, refs, calls, audits = time.perf_counter(), [], 0, []
    shard_dir.mkdir(parents=True)
    def whole_deadline():
        """Soft resource exhaustion is incomplete, never a negative certificate."""
        duration(time.perf_counter() - started, RESOURCES['whole_soft_seconds'], 'whole resource limit: incomplete')
    try:
        for number, row in enumerate(manifest['census']['scopes']):
            whole_deadline()
            saved = structural_scope(row, source_case(row), whole_deadline=whole_deadline)
            calls += len(saved['probes'])
            require(calls <= RESOURCES['max_conditional_calls'], 'conditional call bound')
            whole_deadline()
            path = shard_dir / ('%03d.json.gz' % number)
            write_new(path, saved)
            refs.append(reference(path))
            print(canonical({'producer_scope': number + 1, 'id': row['id'],
                             'pairs': len(saved['probes']),
                             'learned': sum(p['status'] == 'learned' for p in saved['probes'])}), flush=True)
        same(manifest['source_sha256'], sources(), 'source drift during production')
        producer = {'version': VERSION, 'manifest_sha256': checksum(manifest_path), 'status': 'complete',
                    'checkpoints': refs, 'scopes': len(refs), 'conditional_calls': calls,
                    'oracle_calls_before_checkpoint': 0, 'oracle_feedback': False,
                    'producer_seconds': time.perf_counter() - started}
        write_new(producer_path, producer)
        # This persisted complete index is the barrier before any oracle call.
        for row, ref in zip(manifest['census']['scopes'], refs):
            whole_deadline()
            audits.append(offline_audit(row, source_case(row), bound_reference(ref), whole_deadline=whole_deadline))
            whole_deadline()
        summary = summarize(audits)
        result = {'version': VERSION, 'manifest_sha256': checksum(manifest_path),
                  'producer': reference(producer_path), 'status': 'complete', 'passed': summary['passed'],
                  'audits': audits, 'summary': summary, 'total_seconds': time.perf_counter() - started}
        same(manifest['source_sha256'], sources(), 'source drift during offline audit')
        write_new(report_path, result)
        return summary
    except (Exception, KeyboardInterrupt) as error:
        write_new(report_path, {'version': VERSION, 'manifest_sha256': checksum(manifest_path),
                  'status': 'incomplete', 'passed': False, 'completed_producer_scopes': len(refs),
                  'checkpoints': refs, 'completed_offline_scopes': len(audits), 'audits': audits,
                  'reason': type(error).__name__ + ': ' + str(error)})
        raise


def check(manifest_path, report_path, output_path):
    """Replay archived provenance and stored proof trees without new search."""
    require(not Path(output_path).exists(), 'check report exists')
    manifest, report = bound_manifest(manifest_path), read_report(report_path)
    same([report['version'], report['manifest_sha256'], report['status']],
         [VERSION, checksum(manifest_path), 'complete'], 'report binding')
    producer = bound_reference(report['producer'])
    same([producer['version'], producer['manifest_sha256'], producer['status'], producer['scopes'],
          producer['oracle_calls_before_checkpoint'], producer['oracle_feedback']],
         [VERSION, checksum(manifest_path), 'complete', len(manifest['census']['scopes']), 0, False], 'producer barrier')
    refs = producer['checkpoints']
    same(len(refs), len(manifest['census']['scopes']), 'producer scope coverage')
    require(len({ref['path'] for ref in refs}) == len(refs), 'duplicate producer checkpoint')
    saved_rows = [bound_reference(ref) for ref in refs]
    duration(producer['producer_seconds'], RESOURCES['whole_soft_seconds'], 'producer time')
    duration(report['total_seconds'], RESOURCES['whole_soft_seconds'], 'whole time')
    require(sum(saved['producer_seconds'] for saved in saved_rows) <= producer['producer_seconds'] + 1e-6,
            'scope times exceed producer time')
    require(producer['producer_seconds'] <= report['total_seconds'] + 1e-6, 'producer time exceeds whole time')
    calls = sum(len(saved['probes']) for saved in saved_rows)
    same(producer['conditional_calls'], calls, 'conditional call count')
    require(calls <= RESOURCES['max_conditional_calls'], 'conditional call bound')
    same(len(report['audits']), len(saved_rows), 'offline scope coverage')
    audits = [offline_audit(row, source_case(row), saved, evidence=evidence)
              for row, saved, evidence in zip(manifest['census']['scopes'], saved_rows, report['audits'])]
    summary = summarize(audits)
    same([report['summary'], report['passed']], [summary, summary['passed']], 'recomputed result summary')
    result = {'version': VERSION, 'manifest_sha256': checksum(manifest_path), 'report_sha256': checksum(report_path),
              'source_sha256': manifest['source_sha256'], 'evidence_checked': True, 'passed': summary['passed'],
              'summary': summary, 'producer_reruns': 0, 'exact_solver_reruns': 0,
              'oracle_evidence': 'original separator edges plus literal initial and actual prefix anchors only'}
    write_new(output_path, result)
    return result


def main():
    """Expose exclusive prepare, produce/offline-audit, and saved-check stages."""
    parser = ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    prep = commands.add_parser('prepare')
    prep.add_argument('--output', type=Path, required=True)
    run = commands.add_parser('run')
    run.add_argument('--manifest', type=Path, required=True)
    run.add_argument('--output', type=Path, required=True)
    saved = commands.add_parser('check')
    saved.add_argument('--manifest', type=Path, required=True)
    saved.add_argument('--report', type=Path, required=True)
    saved.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if args.command == 'prepare':
        result = prepare(args.output)
    elif args.command == 'run':
        result = execute(args.manifest, args.output)
    else:
        result = check(args.manifest, args.report, args.output)
    print(canonical(result))


if __name__ == '__main__':
    main()
