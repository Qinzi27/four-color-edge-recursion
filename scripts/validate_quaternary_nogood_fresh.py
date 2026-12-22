"""Freeze and audit complete raw-start nogood runs on a declared drawing census.

Geometry-only preparation fixes all inputs before coloring. Every bounded
producer result or explicit failure is saved before raw-edge exact search.
Initialization, the newly generated first step, and its continuation retain
separate obligations even when their complete raw premises share one query.
"""

from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from datetime import datetime, timezone
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts import quaternary_nogood_fresh as core
from scripts import quaternary_nogood_fresh_inputs as inputs
from scripts import validate_quaternary_nogood_step as step_audit
from scripts import validate_quaternary_nogood_chain as chain_audit
from scripts.audit_quaternary_geometry import audit_geometry
from scripts.check_quaternary_nogood_fresh import audit_fresh_nogood
from scripts.exact_extendibility_oracle import solve_exact, verify_exact_result
from scripts.quaternary_geometry_adapter import adapt_exported_geometry
from scripts.validate_global_restart import export_geometries
from scripts.validate_quaternary_scoped_nogoods import (
    canonical, checksum, digest, duration, read_report, require, same, write_new,
)

VERSION = 'quaternary-nogood-fresh-finite-audit-v1'
PROTOCOL = 'docs/QUATERNARY_NOGOOD_FRESH_PROTOCOL-2026-10-09.md'
PARENT = 'outputs/quaternary-nogood-chain-manifest-2026-10-09.json.gz'
NEW_SOURCES = ('scripts/quaternary_nogood_fresh_inputs.py',
               'tests/test_quaternary_nogood_fresh_inputs.py',
               'scripts/quaternary_nogood_fresh.py', 'tests/test_quaternary_nogood_fresh.py',
               'scripts/check_quaternary_nogood_fresh.py', 'tests/test_check_quaternary_nogood_fresh.py',
               'scripts/validate_quaternary_nogood_fresh.py', 'tests/test_validate_quaternary_nogood_fresh.py',
               PROTOCOL)
RESOURCES = {'whole_soft_seconds': 3600, 'case_soft_seconds': 1200, 'cases': 84,
             'step_limit': 36, 'max_pair_probes': 2688, 'max_new_events': 3108,
             'oracle_node_limit': 200000,
             'deadline_checks': 'between calls; no hard interruption of an individual call'}
SCOPE = ('All 84 declared drawing records, including the shared control and all prefixes; '
         'one lowest-index bounded-face anchor equal to 1; start from raw separators. '
         'Exhaustive finite diagonal choices with one declared insertion order, not all '
         'plane graphs, topological isomorphism classes or insertion orders. All outputs '
         'precede exact queries; no oracle feedback, success filter or archived choices.')


def reference(path):
    """Bind exact artifact bytes using portable repository-relative names."""
    path = Path(path).resolve()
    return {'path': path.relative_to(ROOT.resolve()).as_posix(), 'sha256': checksum(path)}


def bound_reference(ref):
    """Check confined path and hash before parsing a producer shard."""
    require(type(ref) is dict and set(ref) == {'path', 'sha256'}, 'reference fields')
    path = (ROOT / ref['path']).resolve()
    path.relative_to(ROOT.resolve())
    same(checksum(path), ref['sha256'], 'artifact byte drift')
    return read_report(path)


def sources():
    """Keep all 341 ancestor bytes and add exactly eight Python files and a protocol."""
    old = read_report(ROOT / PARENT)['source_sha256']
    require(len(old) == 341, 'expected 341 ancestor sources')
    for name, expected in old.items():
        same(checksum(ROOT / name), expected, 'frozen source changed: ' + name)
    require(not set(old).intersection(NEW_SOURCES), 'new source duplicates ancestor')
    result = {**old, **{name: checksum(ROOT / name) for name in NEW_SOURCES}}
    require(len(result) == 350, 'expected 350 frozen sources')
    return result


def prepared_case(record, exported):
    """Bind geometry and one raw anchor; preserve deterministic geometry failures."""
    result = {'id': record['id'], 'input': deepcopy(record), 'export': deepcopy(exported),
              'status': 'input_error', 'geometry': None, 'adapted': None, 'raw': None,
              'geometry_audit': None, 'real_separator_edges': None, 'reason': None}
    try:
        same(exported['key'], record['key'], 'export drawing identity')
        require(exported['status'] == 'geometry_ok', 'geometry export failed: ' + canonical(exported.get('errors', [])))
        require(exported.get('coloring_performed') is False, 'export performed coloring')
        geometry = exported['geometry']
        same(len(geometry['faces']), record['expected_global_faces'], 'expected global face count')
        bounded = [i for i in range(len(geometry['faces'])) if i != geometry['outerFace']]
        require(bool(bounded), 'missing bounded face for initial anchor')
        adapted = adapt_exported_geometry(geometry, anchors={'S%d' % min(bounded): 1}, drawing=record['document'])
        audit, edges = audit_geometry(geometry, adapted)
        require(audit['passed'] is True, 'independent geometry audit failed')
        result.update(status='ready', geometry=deepcopy(geometry), adapted=adapted,
                      raw=deepcopy(adapted['contact_document']), geometry_audit=audit,
                      real_separator_edges=[list(edge) for edge in edges])
    except Exception as error:
        result['reason'] = type(error).__name__ + ': ' + str(error)
    return result


def population():
    """Generate every declared object and export only its geometry, without coloring."""
    inventory = inputs.build_fresh_inputs()
    records = inventory['records']
    require(len(records) == RESOURCES['cases'], 'declared complete drawing census')
    try:
        exported = export_geometries(records)
        require(len(exported) == len(records), 'export coverage differs')
    except Exception as error:
        # The process exception may include a private absolute executable path;
        # save the exception class and a portable reason for every retained row.
        exported = [{'key': record['key'], 'status': 'geometry_error', 'coloring_performed': False,
                     'errors': ['geometry-only process failed: ' + type(error).__name__]} for record in records]
    return {'inventory': inventory, 'overlap': inputs.prior_overlap(records),
            'cases': [prepared_case(record, export) for record, export in zip(records, exported)]}


def verify_population(value):
    """Rebuild drawings and geometry audits from frozen exports, without Node or coloring."""
    inventory = inputs.build_fresh_inputs()
    same(value['inventory'], inventory, 'complete generated inventory')
    same(value['overlap'], inputs.prior_overlap(inventory['records']), 'declared prior overlap binding')
    rows = value['cases']
    same(len(rows), len(inventory['records']), 'all drawing cases retained')
    require(len(rows) == RESOURCES['cases'] and len({r['id'] for r in rows}) == len(rows), 'unique complete case identities')
    for record, row in zip(inventory['records'], rows):
        same(row, prepared_case(record, row['export']), 'complete prepared input binding')
    return value


def declared_counts(value):
    """Count failed inputs explicitly, never remove them from the experiment denominator."""
    rows = value['cases']
    return {'cases': len(rows), 'ready': sum(r['status'] == 'ready' for r in rows),
            'input_errors': sum(r['status'] != 'ready' for r in rows),
            'histories': len(value['inventory']['histories']),
            'prefix_references': sum(len(h['prefix_keys']) for h in value['inventory']['histories'])}


def prepare(path):
    """Freeze sources, complete geometry inputs, overlap and budgets before fresh production."""
    require(not Path(path).exists(), 'manifest exists')
    frozen, cases = sources(), population()
    result = {'version': VERSION, 'source_sha256': frozen, 'population': cases,
              'population_sha256': digest(cases), 'counts': declared_counts(cases),
              'resources': deepcopy(RESOURCES), 'scope': SCOPE, 'environment': step_audit.environment(),
              'new_producer_calls_before_freeze': 0, 'oracle_calls_before_freeze': 0,
              'oracle_feedback': False, 'created_at_utc': datetime.now(timezone.utc).isoformat()}
    verify_population(cases)
    same(frozen, sources(), 'source drift during prepare')
    write_new(path, result)
    return result['counts']


def bound_manifest(path):
    """Bind every source, drawing and saved geometry result before run or certificate replay."""
    value = read_report(path)
    same(value['version'], VERSION, 'manifest version')
    same(value['source_sha256'], sources(), 'frozen source drift')
    verify_population(value['population'])
    same([value['population_sha256'], value['counts']],
         [digest(value['population']), declared_counts(value['population'])], 'population metadata')
    same([value['resources'], value['scope'], value['environment']],
         [RESOURCES, SCOPE, step_audit.environment()], 'formal execution contract')
    same([value['new_producer_calls_before_freeze'], value['oracle_calls_before_freeze'], value['oracle_feedback']],
         [0, 0, False], 'freeze precedes production and exact search')
    return value


def structural_case(row):
    """Run a bounded fresh path or retain an explicit failed-input/producer observation."""
    started = time.perf_counter()
    saved = {'id': row['id'], 'input_sha256': digest(row), 'status': row['status'],
             'result': None, 'reason': row['reason'], 'producer_seconds': 0.0}
    if row['status'] == 'ready':
        try:
            result = core.solve_fresh_nogood(row['raw'], geometry=row['geometry'], adapted=row['adapted'],
                                           step_limit=RESOURCES['step_limit'])
            duration(time.perf_counter() - started, RESOURCES['case_soft_seconds'], 'structural case soft limit')
            saved.update(status='complete', result=result, reason=None)
        except Exception as error:
            saved.update(status='producer_error', reason=type(error).__name__ + ': ' + str(error))
    saved['producer_seconds'] = time.perf_counter() - started
    return saved


def verify_structure(row, saved):
    """Replay complete mathematical evidence; explicit errors can never imply success."""
    require(type(saved) is dict and set(saved) == {'id', 'input_sha256', 'status', 'result', 'reason', 'producer_seconds'},
            'producer case fields')
    same([saved['id'], saved['input_sha256']], [row['id'], digest(row)], 'complete raw input identity')
    duration(saved['producer_seconds'], RESOURCES['whole_soft_seconds'], 'saved producer duration')
    if row['status'] != 'ready':
        same([saved['status'], saved['result'], saved['reason']], ['input_error', None, row['reason']], 'retained input failure')
        return None
    if saved['status'] == 'producer_error':
        require(saved['result'] is None and type(saved['reason']) is str and bool(saved['reason']), 'explicit producer failure')
        return None
    same([saved['status'], saved['reason']], ['complete', None], 'complete structural observation')
    duration(saved['producer_seconds'], RESOURCES['case_soft_seconds'], 'producer case resource bound')
    same(saved['result']['step_limit'], RESOURCES['step_limit'], 'fresh continuation resource limit')
    checked = audit_fresh_nogood(saved['result'], row['raw'], geometry=row['geometry'], adapted=row['adapted'])
    require(checked['passed'] is True, 'fresh complete evidence replay failed')
    return checked


def raw_initial_matrix(raw):
    """Build only direct adjacency/anchor restrictions, without any propagation routine."""
    names, edges, fixed = step_audit.raw_problem({'raw': raw}, {})
    adjacency = set(edges)
    domains = [[fixed[i]] if i in fixed else [1, 2, 3, 4] for i in range(len(names))]
    matrix = []
    for i, left in enumerate(domains):
        row = []
        for j, right in enumerate(domains):
            row.append(sum(1 << (4 * (a - 1) + b - 1) for a in left for b in right
                           if (i != j or a == b) and (tuple(sorted((i, j))) not in adjacency or a != b)))
        matrix.append(row)
    return matrix


def requested_queries(row, result):
    """Keep initialization/first-step/chain obligations and deduplicate full raw premises."""
    names, edges, fixed = step_audit.raw_problem(row, {})
    initial_queries = [[[i, color] for i, color in sorted(fixed.items())]]
    initial_obligations = [{'kind': 'extendibility', 'event_index': None, 'phase': 'initial',
                            'literals': [], 'expected': 'sat', 'oracle_index': 0}]
    if result is not None:
        positions = {name: i for i, name in enumerate(names)}
        baseline, final = raw_initial_matrix(row['raw']), result['base']['outcome']['relations']
        require(all(final[i][j] & ~baseline[i][j] == 0 for i in range(len(names)) for j in range(len(names))),
                'initial propagation grew a direct constraint')
        for deletion in step_audit.matrix_deletions(names, baseline, final, fixed):
            hypothetical = {**fixed, **{positions[side]: color for side, color in deletion['literals']}}
            index = len(initial_queries)
            initial_queries.append([[i, color] for i, color in sorted(hypothetical.items())])
            initial_obligations.append({**deletion, 'event_index': None, 'phase': 'initial',
                                        'expected': 'unsat', 'oracle_index': index})
    sections = [('initial', initial_queries, initial_obligations)]
    if result is not None and result['first_step'] is not None:
        sides, real_edges, queries, obligations = step_audit.requested_queries(row, result['first_step'])
        same([sides, real_edges], [names, edges], 'first-step raw graph')
        sections.append(('first_step', queries, obligations))
        sides, real_edges, queries, obligations = chain_audit.requested_queries(row, result['chain'])
        same([sides, real_edges], [names, edges], 'chain raw graph')
        sections.append(('chain', queries, obligations))
    queries, lookup, obligations = [], {}, []
    for namespace, local_queries, local_obligations in sections:
        indices = []
        for query in local_queries:
            key = canonical(query)
            if key not in lookup:
                lookup[key] = len(queries)
                queries.append(query)
            indices.append(lookup[key])
        for item in local_obligations:
            local = item['oracle_index']
            obligations.append({**item, 'namespace': namespace, 'event_index': item.get('event_index'),
                                'local_oracle_index': local, 'oracle_index': indices[local]})
    return names, edges, queries, obligations


def actual_prefixes(result):
    """Expose every actual prefix, including initialization and the first fresh decision."""
    outcome = result['base']['outcome']
    yield 'initial', None, 'initial', outcome['relations'], outcome['domains']
    if result['first_step'] is not None:
        for phase, _, matrix, domains in step_audit.phase_views(result['first_step']):
            if phase != 'trial':
                yield 'first_step', None, phase, matrix, domains
        for index, phase, state in chain_audit.actual_prefixes(result['chain']):
            yield 'chain', index, phase, state['relations'], state['domains']


def fresh_events(result):
    """Put the first newly generated decision before continuation events in chronological order."""
    if result is None or result['first_step'] is None:
        return
    if result['first_step']['kind'] != 'terminal':
        yield 'first_step', None, result['first_step']
    for index, event in enumerate(result['chain']['events']):
        yield 'chain', index, event


def joint_information(result):
    """Measure local extra information at identical projected-domain structural inputs."""
    if result is None or result['first_step'] is None:
        return []
    rows = [{**item, 'namespace': 'first_step', 'event_index': None}
            for item in step_audit.joint_information(result['first_step'])]
    rows.extend({**item, 'namespace': 'chain'} for item in chain_audit.joint_information(result['chain']))
    for row in rows:
        event = result['first_step'] if row['namespace'] == 'first_step' else result['chain']['events'][row['event_index']]
        stage = event[row['phase']]
        row['relations_identical'] = canonical(stage['structural_outcome']['relations']) == canonical(stage['closure']['relations'])
        row['domains_identical'] = canonical(stage['structural_outcome']['domains']) == canonical(stage['domains'])
    return rows


def offline_audit(row, saved, evidence=None, whole_deadline=None):
    """Check original-edge certificates, all deletion phases and every actual prefix witness."""
    started = time.perf_counter()
    checked = verify_structure(row, saved)
    result = saved['result']
    if row['status'] == 'ready':
        names, edges, queries, obligations = requested_queries(row, result)
    else:
        names, edges, queries, obligations = [], [], [], []
    if evidence is None:
        records = []
        for number, query in enumerate(queries):
            if whole_deadline is not None:
                whole_deadline()
            duration(time.perf_counter() - started, RESOURCES['case_soft_seconds'], 'offline case soft limit')
            records.append({'anchors': query, 'result': solve_exact(len(names), edges, dict(query),
                            node_limit=RESOURCES['oracle_node_limit'])})
            if number and number % 250 == 0:
                print(canonical({'offline_query_progress': number, 'id': row['id'], 'queries': len(queries)}), flush=True)
    else:
        require(type(evidence) is dict and set(evidence) == {'id', 'oracle_records', 'obligations', 'steps', 'witnesses', 'summary'},
                'offline evidence fields')
        same(evidence['id'], row['id'], 'offline case identity')
        records = evidence['oracle_records']
        same(len(records), len(queries), 'all unique raw queries')
    for query, record in zip(queries, records):
        require(type(record) is dict and set(record) == {'anchors', 'result'}, 'oracle record fields')
        same(record['anchors'], query, 'raw-only oracle premise binding')
        same(record['result']['node_limit'], RESOURCES['oracle_node_limit'], 'exact node limit')
        require(verify_exact_result(len(names), edges, dict(query), record['result'])['passed'] is True,
                'independent raw-edge certificate failed')
    counted = [{**item, 'status': records[item['oracle_index']]['result']['status']} for item in obligations]
    actual = {(o['namespace'], o['event_index'], o['phase']): o for o in counted if o['kind'] == 'extendibility'}
    steps = []
    for number, (namespace, index, event) in enumerate(fresh_events(result)):
        before, after = actual[(namespace, index, 'before')], actual[(namespace, index, 'after')]
        rejected = next((o for o in counted if o['kind'] == 'rejection' and o['namespace'] == namespace
                         and o['event_index'] == index), None)
        steps.append({'step_index': number, 'namespace': namespace, 'event_index': index, 'kind': event['kind'],
                      'literal': deepcopy(event['literal']), 'before_status': before['status'], 'after_status': after['status'],
                      'before_oracle_index': before['oracle_index'], 'after_oracle_index': after['oracle_index'],
                      'rejection_status': rejected['status'] if rejected is not None else None,
                      'rejection_oracle_index': rejected['oracle_index'] if rejected is not None else None,
                      'lost_extendibility': before['status'] == 'sat' and after['status'] == 'unsat'})
    witnesses = []
    for namespace, index, phase, matrix, domains in actual_prefixes(result) if result is not None else []:
        item = actual[(namespace, index, phase)]
        exact, retained = records[item['oracle_index']]['result'], None
        if exact['status'] == 'sat':
            colors = exact['witness']
            retained = (all(color in domains[i] for i, color in enumerate(colors))
                        and all(matrix[i][j] & (1 << (4 * (a - 1) + b - 1))
                                for i, a in enumerate(colors) for j, b in enumerate(colors)))
        witnesses.append({'namespace': namespace, 'event_index': index, 'phase': phase,
                          'oracle_index': item['oracle_index'], 'retained': retained})
    failed = sum(o['status'] != 'unknown' and o['status'] != o['expected'] for o in counted)
    unknown = sum(o['status'] == 'unknown' for o in counted)
    deleted = [o for o in counted if o['kind'] in ('unary', 'pair')]
    initial_exact = records[actual[('initial', None, 'initial')]['oracle_index']]['result']['status'] if actual else 'not-run'
    initial_status = checked['initial_status'] if checked else 'not-run'
    final_status = checked['final_status'] if checked else 'not-run'
    prefix_passed = checked is not None and failed == 0 and unknown == 0 and all(w['retained'] is True for w in witnesses)
    completed = final_status == 'solved'
    summary = {'id': row['id'], 'input_status': row['status'], 'producer_status': saved['status'], 'reason': saved['reason'],
               'initial_status': initial_status, 'initial_exact_status': initial_exact, 'final_status': final_status,
               'stop_reason': checked['stop_reason'] if checked else saved['status'],
               'pair_probes': checked['pair_probes'] if checked else 0,
               'learned': checked['learned'] if checked else 0, 'inconclusive': checked['inconclusive'] if checked else 0,
               'truncated': checked['truncated'] if checked else False,
               'first_step_kind': checked['first_step_kind'] if checked else None,
               'first_step_new_events': int(result is not None and result['first_step'] is not None and result['first_step']['kind'] != 'terminal'),
               'chain_new_events': len(result['chain']['events']) if result is not None and result['chain'] is not None else 0,
               'new_events': len(steps), 'new_commits': sum(s['kind'] == 'commit' for s in steps),
               'new_rejections': sum(s['kind'] == 'reject' for s in steps), 'completed': completed,
               'initial_unsound_conflict': initial_status == 'conflict' and initial_exact == 'sat',
               'actual_prefix_obligations': len(actual), 'obligations': len(counted), 'oracle_queries': len(queries),
               'failed_obligations': failed, 'unknown_obligations': unknown,
               'unary_deletion_obligations': sum(o['kind'] == 'unary' for o in deleted),
               'binary_deletion_obligations': sum(o['kind'] == 'pair' for o in deleted),
               'initial_deletion_obligations': sum(o['namespace'] == 'initial' for o in deleted),
               'verified_unsat_deletions': sum(o['status'] == 'unsat' for o in deleted),
               'unsound_deletions': sum(o['status'] == 'sat' for o in deleted),
               'retained_witnesses': sum(w['retained'] is True for w in witnesses),
               'first_lost_extendibility': next((deepcopy(s) for s in steps if s['lost_extendibility']), None),
               'joint_information': joint_information(result), 'prefix_audit_passed': prefix_passed,
               'passed': prefix_passed and completed}
    if checked is not None:
        same([summary['new_events'], summary['new_commits'], summary['new_rejections']],
             [checked['new_events'], checked['new_commits'], checked['new_rejections']], 'first step counts as a fresh event')
    output = {'id': row['id'], 'oracle_records': records, 'obligations': counted,
              'steps': steps, 'witnesses': witnesses, 'summary': summary}
    if evidence is not None:
        same(evidence, output, 'complete independent saved audit reconstruction')
    else:
        duration(time.perf_counter() - started, RESOURCES['case_soft_seconds'], 'offline case soft limit')
        if whole_deadline is not None:
            whole_deadline()
    return output


def summarize(audits):
    """Separate retained errors, actual-path safety, full completion and local joint gains."""
    rows = [a['summary'] for a in audits]
    sums = ('pair_probes', 'learned', 'inconclusive', 'first_step_new_events', 'chain_new_events',
            'new_events', 'new_commits', 'new_rejections', 'actual_prefix_obligations', 'obligations',
            'oracle_queries', 'failed_obligations', 'unknown_obligations', 'unary_deletion_obligations',
            'binary_deletion_obligations', 'initial_deletion_obligations', 'verified_unsat_deletions',
            'unsound_deletions', 'retained_witnesses')
    result = {key: sum(r[key] for r in rows) for key in sums}
    result.update(cases=len(rows), input_errors=sum(r['input_status'] != 'ready' for r in rows),
                  producer_errors=sum(r['producer_status'] == 'producer_error' for r in rows),
                  truncated_cases=sum(bool(r['truncated']) for r in rows),
                  completed_cases=sum(r['completed'] for r in rows),
                  initial_unsound_conflicts=sum(r['initial_unsound_conflict'] for r in rows),
                  cases_with_lost_extendibility=sum(r['first_lost_extendibility'] is not None for r in rows),
                  first_lost_extendibility=next(({'id': r['id'], **r['first_lost_extendibility']} for r in rows
                                                 if r['first_lost_extendibility'] is not None), None),
                  prefix_audits_passed=bool(rows) and all(r['prefix_audit_passed'] for r in rows),
                  passed=bool(rows) and all(r['passed'] for r in rows), oracle_feedback=False)
    for field in ('initial_status', 'initial_exact_status', 'final_status', 'stop_reason'):
        result[field + '_counts'] = dict(sorted(Counter(r[field] for r in rows).items()))
    result['joint_information'] = {namespace: {phase: {kind: sum(item[kind] for r in rows for item in r['joint_information']
         if item['namespace'] == namespace and item['phase'] == phase) for kind in ('unary', 'binary')}
         for phase in ('trial', 'after')} for namespace in ('first_step', 'chain')}
    result['joint_stages'] = sum(len(r['joint_information']) for r in rows)
    result['joint_relations_identical'] = sum(item['relations_identical'] for r in rows for item in r['joint_information'])
    result['joint_domains_identical'] = sum(item['domains_identical'] for r in rows for item in r['joint_information'])
    return result


def execute(manifest_path, report_path):
    """Persist every complete/error case and an all-case barrier before the first exact search."""
    manifest, report_path = bound_manifest(manifest_path), Path(report_path)
    require(not report_path.exists(), 'report exists')
    index_path = report_path.with_name(report_path.name + '.producer.json.gz')
    directory = report_path.with_name(report_path.name + '.producer')
    require(not index_path.exists() and not directory.exists(), 'producer artifacts exist')
    started, refs, audits, events, probes = time.perf_counter(), [], [], 0, 0
    directory.mkdir(parents=True)
    def deadline():
        """Call-boundary soft limits preserve partial evidence rather than assert success."""
        duration(time.perf_counter() - started, RESOURCES['whole_soft_seconds'], 'whole run soft limit: incomplete')
    try:
        for number, row in enumerate(manifest['population']['cases']):
            deadline()
            print(canonical({'producer_case_start': number + 1, 'id': row['id']}), flush=True)
            saved = structural_case(row)
            events += sum(1 for _ in fresh_events(saved['result']))
            probes += len(saved['result']['probes']) if saved['result'] is not None else 0
            path = directory / ('%03d.json.gz' % number)
            write_new(path, saved)
            refs.append(reference(path))
            require(events <= RESOURCES['max_new_events'] and probes <= RESOURCES['max_pair_probes'], 'formal total resource counts')
            deadline()
            print(canonical({'producer_case': number + 1, 'id': row['id'], 'status': saved['status'],
                             'new_events': sum(1 for _ in fresh_events(saved['result']))}), flush=True)
        bound_manifest(manifest_path)
        producer = {'version': VERSION, 'manifest_sha256': checksum(manifest_path), 'status': 'complete',
                    'checkpoints': refs, 'cases': len(refs), 'new_events': events, 'pair_probes': probes,
                    'oracle_calls_before_checkpoint': 0, 'oracle_feedback': False,
                    'producer_seconds': time.perf_counter() - started}
        write_new(index_path, producer)
        for number, (row, ref) in enumerate(zip(manifest['population']['cases'], refs)):
            deadline()
            print(canonical({'offline_case_start': number + 1, 'id': row['id']}), flush=True)
            audited = offline_audit(row, bound_reference(ref), whole_deadline=deadline)
            audits.append(audited)
            print(canonical({'offline_case': number + 1, 'id': row['id'], 'queries': audited['summary']['oracle_queries'],
                             'passed': audited['summary']['passed']}), flush=True)
        bound_manifest(manifest_path)
        deadline()
        summary = summarize(audits)
        write_new(report_path, {'version': VERSION, 'manifest_sha256': checksum(manifest_path), 'status': 'complete',
                  'producer': reference(index_path), 'passed': summary['passed'], 'audits': audits,
                  'summary': summary, 'total_seconds': time.perf_counter() - started})
        return summary
    except (Exception, KeyboardInterrupt) as error:
        write_new(report_path, {'version': VERSION, 'manifest_sha256': checksum(manifest_path), 'status': 'incomplete',
                  'passed': False, 'completed_producer_cases': len(refs), 'checkpoints': refs,
                  'completed_offline_cases': len(audits), 'audits': audits,
                  'reason': type(error).__name__ + ': ' + str(error)})
        raise


def check(manifest_path, report_path, output_path):
    """Recompute the complete finite audit using saved certificates and zero producer/search calls."""
    require(not Path(output_path).exists(), 'check output exists')
    manifest, report = bound_manifest(manifest_path), read_report(report_path)
    same([report['version'], report['manifest_sha256'], report['status']],
         [VERSION, checksum(manifest_path), 'complete'], 'report identity')
    producer = bound_reference(report['producer'])
    rows, refs = manifest['population']['cases'], producer['checkpoints']
    same([producer['version'], producer['manifest_sha256'], producer['status'], producer['cases'],
          producer['oracle_calls_before_checkpoint'], producer['oracle_feedback']],
         [VERSION, checksum(manifest_path), 'complete', len(rows), 0, False], 'complete all-case producer barrier')
    same([len(refs), len(report['audits'])], [len(rows), len(rows)], 'complete case and audit coverage')
    require(len({ref['path'] for ref in refs}) == len(refs), 'duplicate checkpoint path')
    duration(producer['producer_seconds'], RESOURCES['whole_soft_seconds'], 'producer duration')
    duration(report['total_seconds'], RESOURCES['whole_soft_seconds'], 'whole duration')
    require(producer['producer_seconds'] <= report['total_seconds'] + 1e-6, 'producer duration exceeds total')
    audits, events, probes, seconds = [], 0, 0, 0.0
    for number, (row, ref, evidence) in enumerate(zip(rows, refs, report['audits'])):
        print(canonical({'check_case_start': number + 1, 'id': row['id']}), flush=True)
        saved = bound_reference(ref)
        events += sum(1 for _ in fresh_events(saved['result']))
        probes += len(saved['result']['probes']) if saved['result'] is not None else 0
        seconds += saved['producer_seconds']
        audits.append(offline_audit(row, saved, evidence))
        print(canonical({'checked_case': number + 1, 'id': row['id'], 'passed': audits[-1]['summary']['passed']}), flush=True)
    same([producer['new_events'], producer['pair_probes']], [events, probes], 'complete fresh production counts')
    require(events <= RESOURCES['max_new_events'] and probes <= RESOURCES['max_pair_probes'], 'total resource bounds')
    require(seconds <= producer['producer_seconds'] + 1e-6, 'individual case times exceed production')
    summary = summarize(audits)
    same([report['summary'], report['passed']], [summary, summary['passed']], 'recomputed complete summary')
    bound_manifest(manifest_path)
    result = {'version': VERSION, 'manifest_sha256': checksum(manifest_path), 'report_sha256': checksum(report_path),
              'source_sha256': manifest['source_sha256'], 'evidence_checked': True, 'passed': summary['passed'],
              'summary': summary, 'producer_reruns': 0, 'exact_solver_reruns': 0,
              'oracle_evidence': 'raw separators, original anchors, actual commitments and explicit audit literals only'}
    write_new(output_path, result)
    return result


def main():
    """Expose exclusive preparation, complete fresh execution and certificate-only checking."""
    parser = ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    prep = commands.add_parser('prepare')
    prep.add_argument('--manifest', '--output', dest='output', type=Path, required=True)
    run = commands.add_parser('run')
    run.add_argument('--manifest', type=Path, required=True)
    run.add_argument('--output', type=Path, required=True)
    saved = commands.add_parser('check')
    saved.add_argument('--manifest', type=Path, required=True)
    saved.add_argument('--report', type=Path, required=True)
    saved.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = (prepare(args.output) if args.command == 'prepare' else execute(args.manifest, args.output)
              if args.command == 'run' else check(args.manifest, args.report, args.output))
    print(canonical(result))


if __name__ == '__main__':
    main()
