"""Freeze paired raw-start runs differing only in initial pair probing.

The 84 prior drawings are an explicit regression census. Two anchor scenarios
on a known eleven-face drawing are development controls selected for prior
learning, not held-out evidence. Every on/off structural record is persisted
before any exact query. Saved checking uses certificates without new search.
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

from scripts import quaternary_nogood_ablation as core
from scripts import validate_quaternary_nogood_fresh as fresh
from scripts import validate_quaternary_nogood_step as step_audit
from scripts import validate_quaternary_nogood_chain as chain_audit
from scripts.audit_quaternary_geometry import audit_geometry
from scripts.check_quaternary_nogood_ablation import audit_ablation
from scripts.exact_extendibility_oracle import solve_exact, verify_exact_result
from scripts.quaternary_geometry_adapter import adapt_exported_geometry
from scripts.validate_quaternary_scoped_nogoods import (
    canonical, checksum, digest, duration, read_report, require, same, write_new,
)

VERSION = 'quaternary-nogood-ablation-finite-audit-v1'
PARENT = 'outputs/quaternary-nogood-fresh-manifest-2026-10-09.json.gz'
CONTROL = 'outputs/quaternary-triangle-saturation-manifest-2026-10-01.json.gz'
CONTROL_KEY = 'b3efb8c9c80d16bd47582206a118895255e72660650ced00424d701e63ba0b91'
PROTOCOL = 'docs/QUATERNARY_NOGOOD_ABLATION_PROTOCOL-2026-10-18.md'
NEW_SOURCES = ('scripts/quaternary_nogood_ablation.py',
               'scripts/check_quaternary_nogood_ablation.py',
               'scripts/validate_quaternary_nogood_ablation.py',
               'tests/test_quaternary_nogood_ablation.py',
               'tests/test_check_quaternary_nogood_ablation.py',
               'tests/test_validate_quaternary_nogood_ablation.py', PROTOCOL)
RESOURCES = {'whole_soft_seconds': 7200, 'case_soft_seconds': 1200,
             'pairs': 86, 'runs': 172, 'step_limit': 44,
             'max_pair_probes': 2752, 'max_new_events': 7740,
             'oracle_node_limit': 200000,
             'deadline_checks': 'between calls; no hard interruption of an individual call'}
SCOPE = ('Paired on/off initial pair probing on 84 prior grid-diagonal drawings and '
         'two known learning controls on one eleven-face drawing. Development/regression '
         'inputs, no held-out claim. Same raw inputs, zero-budget initialization, cap32 '
         'candidate census, low-color choice and continuation. Alternating pair order; '
         'all 172 structural outputs precede raw-edge exact queries. No oracle feedback.')

# These read-only obligation extractors have no mode-dependent policy. The new
# checker first binds mode and provenance, then these frozen functions express
# exactly the same raw-edge safety obligations for either path.
requested_queries = fresh.requested_queries
actual_prefixes = fresh.actual_prefixes
fresh_events = fresh.fresh_events
joint_information = fresh.joint_information
raw_initial_matrix = fresh.raw_initial_matrix


def reference(path):
    """Bind exact bytes by portable, confined repository-relative names."""
    path = Path(path).resolve()
    return {'path': path.relative_to(ROOT.resolve()).as_posix(), 'sha256': checksum(path)}


def bound_reference(ref):
    """Validate a reference before exposing any saved mathematical evidence."""
    require(type(ref) is dict and set(ref) == {'path', 'sha256'}, 'reference fields')
    path = (ROOT / ref['path']).resolve()
    path.relative_to(ROOT.resolve())
    same(checksum(path), ref['sha256'], 'artifact byte drift')
    return read_report(path)


def sources():
    """Preserve all 350 ancestors and freeze six new Python files and protocol."""
    old = read_report(ROOT / PARENT)['source_sha256']
    require(len(old) == 350, 'expected 350 frozen ancestor sources')
    for name, expected in old.items():
        same(checksum(ROOT / name), expected, 'frozen ancestor changed: ' + name)
    require(not set(old).intersection(NEW_SOURCES), 'new source duplicates ancestor')
    return {**old, **{name: checksum(ROOT / name) for name in NEW_SOURCES}}


def population():
    """Reuse original raw drawings and rebuild controls without reading old colors.

    The earlier preparation manifest contains geometry and raw inputs only.
    The control manifest's record 10 also contains no producer coloring. Its
    two explicitly named anchor scenarios are fixed here before production.
    """
    parent = read_report(ROOT / PARENT)
    fresh.verify_population(parent['population'])
    rows = deepcopy(parent['population']['cases'])
    require(len(rows) == 84, 'complete prior regression census required')
    for row in rows:
        row['cohort'] = 'grid-regression'
    source = read_report(ROOT / CONTROL)['records'][10]
    same([source['key'], source['eligibility']], [CONTROL_KEY, 'ready'], 'known control identity')
    geometry = source['export']['geometry']
    same(len(geometry['faces']), 11, 'eleven-face control')
    for name, anchors in (('one-bounded-anchor', {'S1': 1}),
                          ('legacy-frame-anchors', {'S0': 1, 'S1': 2})):
        drawing = source['original']['document']
        adapted = adapt_exported_geometry(geometry, anchors=anchors, drawing=drawing)
        audit, edges = audit_geometry(geometry, adapted)
        require(audit['passed'] and len(edges) == 19, 'control geometry and real edges')
        rows.append({'id': 'control-010-' + name, 'cohort': 'known-learning-control',
                     'status': 'ready', 'reason': None, 'geometry': deepcopy(geometry),
                     'adapted': adapted, 'raw': deepcopy(adapted['contact_document']),
                     'geometry_audit': audit, 'real_separator_edges': [list(e) for e in edges],
                     'input': {'key': CONTROL_KEY, 'document': deepcopy(drawing)},
                     'source_record': 10, 'scenario': name})
    return {'parent': reference(ROOT / PARENT), 'control_manifest': reference(ROOT / CONTROL),
            'cases': rows, 'random_seeds': [], 'outcome_selected_controls': True,
            'held_out_inputs': False, 'geometry_export_rerun': False}


def verify_population(value):
    """Reconstruct all inputs and anchors while never running a coloring policy."""
    same(value, population(), 'complete paired population and source binding')
    rows = value['cases']
    require(len(rows) == RESOURCES['pairs'] and len({r['id'] for r in rows}) == len(rows),
            'paired census coverage or duplicate identifiers')


def execution_order(rows):
    """Alternate the order within pairs deterministically, without randomness."""
    for index, row in enumerate(rows):
        for mode in (('on', 'off') if index % 2 == 0 else ('off', 'on')):
            yield index, row, mode


def declared_counts(value):
    """Keep all declared pairs in denominators, including any preparation errors."""
    rows = value['cases']
    return {'pairs': len(rows), 'runs': 2 * len(rows),
            'ready_pairs': sum(r['status'] == 'ready' for r in rows),
            'cohorts': dict(sorted(Counter(r['cohort'] for r in rows).items()))}


def prepare(path):
    """Freeze sources, full inputs and costs before any formal on/off run."""
    require(not Path(path).exists(), 'manifest exists')
    frozen, inputs = sources(), population()
    verify_population(inputs)
    value = {'version': VERSION, 'source_sha256': frozen, 'population': inputs,
             'population_sha256': digest(inputs), 'counts': declared_counts(inputs),
             'resources': deepcopy(RESOURCES), 'scope': SCOPE,
             'environment': step_audit.environment(), 'oracle_feedback': False,
             'new_producer_calls_before_freeze': 0, 'oracle_calls_before_freeze': 0,
             'created_at_utc': datetime.now(timezone.utc).isoformat()}
    same(frozen, sources(), 'sources changed during freeze')
    write_new(path, value)
    return value['counts']


def bound_manifest(path):
    """Verify the complete frozen contract before running or saved replay."""
    value = read_report(path)
    same(value['version'], VERSION, 'manifest version')
    same(value['source_sha256'], sources(), 'frozen source drift')
    verify_population(value['population'])
    same([value['population_sha256'], value['counts']],
         [digest(value['population']), declared_counts(value['population'])], 'input metadata')
    same([value['resources'], value['scope'], value['environment']],
         [RESOURCES, SCOPE, step_audit.environment()], 'formal contract')
    same([value['new_producer_calls_before_freeze'], value['oracle_calls_before_freeze'],
          value['oracle_feedback']], [0, 0, False], 'freeze precedes formal work')
    return value


def structural_case(row, mode):
    """Run one mode with the same explicit budgets and retain any failed run."""
    require(mode in ('on', 'off'), 'invalid ablation mode')
    started = time.perf_counter()
    saved = {'id': row['id'], 'mode': mode, 'input_sha256': digest(row),
             'status': row['status'], 'result': None, 'reason': row['reason'],
             'producer_seconds': 0.0}
    if row['status'] == 'ready':
        try:
            result = core.solve_ablation(row['raw'], geometry=row['geometry'], adapted=row['adapted'],
                                         step_limit=RESOURCES['step_limit'], mode=mode)
            duration(time.perf_counter() - started, RESOURCES['case_soft_seconds'], 'structural soft limit')
            saved.update(status='complete', result=result, reason=None)
        except Exception as error:
            saved.update(status='producer_error', reason=type(error).__name__ + ': ' + str(error))
    saved['producer_seconds'] = time.perf_counter() - started
    return saved


def verify_structure(row, saved):
    """Bind mode, input, resources and full mathematical trace without production."""
    same(sorted(saved), sorted(('id', 'mode', 'input_sha256', 'status', 'result', 'reason',
                                'producer_seconds')), 'producer fields')
    require(saved['mode'] in ('on', 'off'), 'invalid saved mode')
    same([saved['id'], saved['input_sha256']], [row['id'], digest(row)], 'raw input identity')
    duration(saved['producer_seconds'], RESOURCES['whole_soft_seconds'], 'saved producer time')
    if row['status'] != 'ready':
        same([saved['status'], saved['result'], saved['reason']],
             ['input_error', None, row['reason']], 'retained input error')
        return None
    if saved['status'] == 'producer_error':
        require(saved['result'] is None and type(saved['reason']) is str and bool(saved['reason']),
                'explicit producer failure')
        return None
    same([saved['status'], saved['reason']], ['complete', None], 'complete structural run')
    duration(saved['producer_seconds'], RESOURCES['case_soft_seconds'], 'case time bound')
    same([saved['result']['mode'], saved['result']['step_limit']],
         [saved['mode'], RESOURCES['step_limit']], 'mode and step bound')
    return audit_ablation(saved['result'], row['raw'], geometry=row['geometry'], adapted=row['adapted'])


def semantic_path(result):
    """Extract full semantic states, omitting only differing proof containers.

    Trials retain temporary assumptions separately from actual commitments.
    No pair-matrix entry, state word, equality or inequality is projected away.
    First-step and chain states share the same explicit view.
    """
    base = result['base']
    def state(document, matrix, domains, status, commitments, assumption=None):
        return {'document': document, 'relations': matrix, 'domains': domains,
                'status': status, 'commitments': commitments, 'assumption': assumption}
    path = [{'stage': 'base', 'state': state(base['document'], base['outcome']['relations'],
             base['outcome']['domains'], base['outcome']['status'], {})}]
    closed = result['closure']
    if closed is None:
        return path
    path.append({'stage': 'initial-closure', 'state': state(base['document'], closed['closure']['relations'],
                 closed['domains'], closed['status'], {})})
    for number, (_, _, event) in enumerate(fresh_events(result)):
        for phase in ('trial', 'after'):
            value = event[phase]
            path.append({'stage': f'event-{number}-{phase}', 'state': state(
                value['document'], value['closure']['relations'], value['domains'], value['status'],
                event['commitments_before' if phase == 'trial' else 'commitments_after'],
                event['literal'] if phase == 'trial' else None)})
    final = result['chain']['final_state']
    path.append({'stage': 'final', 'state': state(final['document'], final['relations'],
                 final['domains'], final['status'], final['commitments'])})
    return path


def compare_pair(row, on, off):
    """Compare same-input paths and disclose the first full-state divergence.

    Only initial closure differences have identical premises by construction.
    Later differences are reported as trajectory differences, never summed as
    extra inference when preceding states may already differ.
    """
    same([on['id'], off['id'], on['mode'], off['mode'], on['input_sha256'], off['input_sha256']],
         [row['id'], row['id'], 'on', 'off', digest(row), digest(row)], 'paired identity')
    result = {'id': row['id'], 'cohort': row.get('cohort', 'unit'),
              'comparable': on['status'] == off['status'] == 'complete',
              'on_seconds': on['producer_seconds'], 'off_seconds': off['producer_seconds']}
    if not result['comparable']:
        return result
    left, right = on['result'], off['result']
    # The common baseline and candidate list must actually agree, not merely
    # have originated from calls whose arguments happened to look similar.
    same(left['base'], right['base'], 'paired initialization drift')
    same(left['selection'], right['selection'], 'paired initial target census drift')
    paths = [semantic_path(item) for item in (left, right)]
    decisions = [[{field: event[field] for field in
                  ('kind', 'literal', 'selection', 'commitments_before', 'commitments_after')}
                  for _, _, event in fresh_events(item)] for item in (left, right)]
    differences = []
    for index in range(max(map(len, paths))):
        a = paths[0][index] if index < len(paths[0]) else None
        b = paths[1][index] if index < len(paths[1]) else None
        if canonical(a) != canonical(b):
            differences.append({'position': index, 'on_stage': a['stage'] if a else None,
                                'off_stage': b['stage'] if b else None,
                                'on_state_sha256': digest(a), 'off_state_sha256': digest(b)})
    extra = {'unary': 0, 'pair': 0}
    if left['closure'] is not None and right['closure'] is not None:
        names, _, fixed = step_audit.raw_problem(row, {})
        lmat, rmat = (item['closure']['closure']['relations'] for item in (left, right))
        require(all(lmat[i][j] & ~rmat[i][j] == 0 for i in range(len(names)) for j in range(len(names))),
                'on initial closure must refine off at identical premises')
        for deletion in step_audit.matrix_deletions(names, rmat, lmat, fixed):
            extra[deletion['kind']] += 1
    result.update(initial_base_identical=True, initial_selection_identical=True,
                  event_sequence_identical=canonical(decisions[0]) == canonical(decisions[1]),
                  state_path_identical=not differences,
                  final_state_identical=canonical(paths[0][-1]['state']) == canonical(paths[1][-1]['state']),
                  first_difference=differences[0] if differences else None,
                  differing_state_positions=len(differences),
                  initial_extra_unary=extra['unary'], initial_extra_binary=extra['pair'],
                  on_new_events=len(decisions[0]), off_new_events=len(decisions[1]),
                  on_learned=sum(p['status'] == 'learned' for p in left['probes']),
                  off_learned=sum(p['status'] == 'learned' for p in right['probes']))
    return result


def offline_audit(row, saved, evidence=None, whole_deadline=None):
    """Check original-edge certificates, deletions and every prefix witness.

    This audit follows the frozen fresh audit verbatim except for dispatch to
    this module's mode-aware verify_structure. Both modes keep the same exact
    query/certificate policy; no monkeypatch or schema impersonation is used.
    """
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


def summarize(rows, audits, comparisons):
    """Separate mode/cohort counts, actual path changes and paired observed costs."""
    require(len(audits) == 2 * len(rows), 'mode audit coverage')
    by_mode = {mode: fresh.summarize([a['evidence'] for a in audits if a['mode'] == mode])
               for mode in ('on', 'off')}
    cohorts = {}
    for cohort in sorted({r.get('cohort', 'unit') for r in rows}):
        selected = [c for c in comparisons if c['cohort'] == cohort]
        complete = [c for c in selected if c['comparable']]
        times = {mode: sum(c[mode + '_seconds'] for c in selected) for mode in ('on', 'off')}
        cohorts[cohort] = {'pairs': len(selected), 'comparable_pairs': len(complete),
            **{key: sum(c[key] for c in complete) for key in
               ('event_sequence_identical', 'state_path_identical', 'final_state_identical',
                'initial_extra_unary', 'initial_extra_binary', 'on_learned', 'off_learned')},
            'producer_seconds': times, 'on_minus_off_seconds': times['on'] - times['off'],
            'on_over_off_ratio': times['on'] / times['off'] if times['off'] else None,
            'on_slower_pairs': sum(c['on_seconds'] > c['off_seconds'] for c in selected)}
    return {'pairs': len(rows), 'runs': len(audits), 'by_mode': by_mode, 'cohorts': cohorts,
            'all_pairs_comparable': all(c['comparable'] for c in comparisons),
            'all_decisions_identical': all(c.get('event_sequence_identical') is True for c in comparisons),
            'all_final_states_identical': all(c.get('final_state_identical') is True for c in comparisons),
            'passed': all(m['passed'] for m in by_mode.values()) and
                      len(comparisons) == len(rows) and all(c['comparable'] for c in comparisons),
            'oracle_feedback': False,
            'cost_scope': 'one paired sequential run; producer includes built-in certificate audits; '
                          'no repeated timing or statistical performance claim'}


def execute(manifest_path, report_path):
    """Save every on/off shard and complete ordered barrier before exact search."""
    manifest, report_path = bound_manifest(manifest_path), Path(report_path)
    require(not report_path.exists(), 'report exists')
    index_path = report_path.with_name(report_path.name + '.producer.json.gz')
    directory = report_path.with_name(report_path.name + '.producer')
    require(not index_path.exists() and not directory.exists(), 'producer artifacts exist')
    rows, refs, audits, comparisons = manifest['population']['cases'], [], [], []
    started, events, probes = time.perf_counter(), 0, 0
    directory.mkdir(parents=True)
    def deadline():
        """Stop only at call boundaries and preserve unfinished evidence honestly."""
        duration(time.perf_counter() - started, RESOURCES['whole_soft_seconds'], 'whole run: incomplete')
    try:
        for pair_index, row, mode in execution_order(rows):
            deadline()
            print(canonical({'producer_start': len(refs) + 1, 'id': row['id'], 'mode': mode}), flush=True)
            saved = structural_case(row, mode)
            events += sum(1 for _ in fresh_events(saved['result']))
            probes += len(saved['result']['probes']) if saved['result'] is not None else 0
            path = directory / ('%03d-%s.json.gz' % (pair_index, mode))
            write_new(path, saved)
            refs.append({'pair_index': pair_index, 'id': row['id'], 'mode': mode, 'artifact': reference(path)})
            require(events <= RESOURCES['max_new_events'] and probes <= RESOURCES['max_pair_probes'],
                    'total resource counts')
            print(canonical({'producer_done': len(refs), 'id': row['id'], 'mode': mode,
                             'status': saved['status'], 'seconds': saved['producer_seconds']}), flush=True)
        bound_manifest(manifest_path)
        producer = {'version': VERSION, 'manifest_sha256': checksum(manifest_path), 'status': 'complete',
                    'checkpoints': refs, 'runs': len(refs), 'new_events': events, 'pair_probes': probes,
                    'oracle_calls_before_checkpoint': 0, 'oracle_feedback': False,
                    'producer_seconds': time.perf_counter() - started}
        write_new(index_path, producer)
        # Read the complete barrier back from disk before opening the exact stage.
        same(bound_reference(reference(index_path)), producer, 'persisted all-mode barrier')
        for ref in refs:
            deadline()
            row = rows[ref['pair_index']]
            print(canonical({'offline_start': len(audits) + 1, 'id': row['id'], 'mode': ref['mode']}), flush=True)
            saved = bound_reference(ref['artifact'])
            evidence = offline_audit(row, saved, whole_deadline=deadline)
            audits.append({'id': row['id'], 'mode': ref['mode'], 'evidence': evidence})
        lookup = {(ref['id'], ref['mode']): ref['artifact'] for ref in refs}
        for row in rows:
            comparisons.append(compare_pair(row, *(bound_reference(lookup[row['id'], mode]) for mode in ('on', 'off'))))
        bound_manifest(manifest_path)
        deadline()
        summary = summarize(rows, audits, comparisons)
        write_new(report_path, {'version': VERSION, 'manifest_sha256': checksum(manifest_path),
                  'status': 'complete', 'producer': reference(index_path), 'passed': summary['passed'],
                  'audits': audits, 'comparisons': comparisons, 'summary': summary,
                  'total_seconds': time.perf_counter() - started})
        return summary
    except (Exception, KeyboardInterrupt) as error:
        write_new(report_path, {'version': VERSION, 'manifest_sha256': checksum(manifest_path),
                  'status': 'incomplete', 'passed': False, 'checkpoints': refs, 'audits': audits,
                  'completed_producer_runs': len(refs), 'completed_offline_runs': len(audits),
                  'reason': type(error).__name__ + ': ' + str(error)})
        raise


def check(manifest_path, report_path, output_path):
    """Rebuild both audits and comparisons from saved proofs, with no search."""
    require(not Path(output_path).exists(), 'check output exists')
    manifest, report = bound_manifest(manifest_path), read_report(report_path)
    same([report['version'], report['manifest_sha256'], report['status']],
         [VERSION, checksum(manifest_path), 'complete'], 'report identity')
    rows = manifest['population']['cases']
    producer = bound_reference(report['producer'])
    same([producer['version'], producer['manifest_sha256'], producer['status'], producer['runs'],
          producer['oracle_calls_before_checkpoint'], producer['oracle_feedback']],
         [VERSION, checksum(manifest_path), 'complete', 2 * len(rows), 0, False], 'complete paired barrier')
    refs = producer['checkpoints']
    same([len(refs), len(report['audits']), len(report['comparisons'])],
         [2 * len(rows), 2 * len(rows), len(rows)], 'all paired evidence coverage')
    require(len({ref['artifact']['path'] for ref in refs}) == len(refs), 'duplicate checkpoint paths')
    duration(producer['producer_seconds'], RESOURCES['whole_soft_seconds'], 'producer duration')
    duration(report['total_seconds'], RESOURCES['whole_soft_seconds'], 'total duration')
    require(producer['producer_seconds'] <= report['total_seconds'] + 1e-6, 'producer exceeds total')
    audits, comparisons, events, probes, seconds = [], [], 0, 0, 0.0
    for (index, row, mode), ref, evidence in zip(execution_order(rows), refs, report['audits']):
        same(sorted(ref), sorted(('pair_index', 'id', 'mode', 'artifact')), 'reference wrapper fields')
        same([ref['pair_index'], ref['id'], ref['mode']], [index, row['id'], mode], 'ordered paired coverage')
        same(sorted(evidence), sorted(('id', 'mode', 'evidence')), 'audit wrapper fields')
        same([evidence['id'], evidence['mode']], [row['id'], mode], 'mode audit identity')
        saved = bound_reference(ref['artifact'])
        same(saved['mode'], mode, 'checkpoint mode identity')
        events += sum(1 for _ in fresh_events(saved['result']))
        probes += len(saved['result']['probes']) if saved['result'] is not None else 0
        seconds += saved['producer_seconds']
        audits.append({'id': row['id'], 'mode': mode,
                       'evidence': offline_audit(row, saved, evidence['evidence'])})
        print(canonical({'checked_run': len(audits), 'id': row['id'], 'mode': mode}), flush=True)
    lookup = {(ref['id'], ref['mode']): ref['artifact'] for ref in refs}
    for row in rows:
        comparisons.append(compare_pair(row, *(bound_reference(lookup[row['id'], mode]) for mode in ('on', 'off'))))
    same([producer['new_events'], producer['pair_probes']], [events, probes], 'production counts')
    require(events <= RESOURCES['max_new_events'] and probes <= RESOURCES['max_pair_probes'], 'resource counts')
    require(seconds <= producer['producer_seconds'] + 1e-6, 'case times exceed producer time')
    same(report['comparisons'], comparisons, 'complete pair comparison replay')
    summary = summarize(rows, audits, comparisons)
    same([report['summary'], report['passed']], [summary, summary['passed']], 'complete summary replay')
    bound_manifest(manifest_path)
    result = {'version': VERSION, 'manifest_sha256': checksum(manifest_path),
              'report_sha256': checksum(report_path), 'source_sha256': manifest['source_sha256'],
              'passed': summary['passed'], 'summary': summary, 'evidence_checked': True,
              'producer_reruns': 0, 'exact_solver_reruns': 0}
    write_new(output_path, result)
    return result


def main():
    """Expose exclusive freeze/run/replay commands with explicit artifact names."""
    parser = ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    prep = commands.add_parser('prepare')
    prep.add_argument('--manifest', required=True, type=Path)
    run = commands.add_parser('run')
    run.add_argument('--manifest', required=True, type=Path)
    run.add_argument('--output', required=True, type=Path)
    replay = commands.add_parser('check')
    replay.add_argument('--manifest', required=True, type=Path)
    replay.add_argument('--report', required=True, type=Path)
    replay.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    if args.command == 'prepare':
        result = prepare(args.manifest)
    elif args.command == 'run':
        result = execute(args.manifest, args.output)
    else:
        result = check(args.manifest, args.report, args.output)
    print(canonical(result), flush=True)
    return 0 if result.get('passed', True) else 1


if __name__ == '__main__':
    raise SystemExit(main())


