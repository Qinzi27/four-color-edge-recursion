"""Freeze and audit bounded continuation of all previously saved nogood steps.

Every continuation starts at the actual retained state of its saved single
step. All structural chains are persisted before raw-edge exact queries begin.
The independent saved check replays certificates, never producers or searches.
Repeated prefix obligations and scope-local unique queries are reported apart.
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

from scripts import quaternary_nogood_chain as core
from scripts import validate_quaternary_nogood_step as previous
from scripts.check_quaternary_nogood_chain import audit_low_color_chain
from scripts.exact_extendibility_oracle import solve_exact, verify_exact_result
from scripts.validate_quaternary_scoped_nogoods import (
    canonical, checksum, digest, duration, read_report, require, same, write_new,
)

VERSION = 'quaternary-nogood-chain-finite-audit-v1'
PROTOCOL = 'docs/QUATERNARY_NOGOOD_CHAIN_PROTOCOL-2026-10-09.md'
PARENT = 'outputs/quaternary-nogood-step-manifest-2026-10-09.json.gz'
PARENT_REPORT = 'outputs/quaternary-nogood-step-2026-10-09.json.gz'
PARENT_INDEX = PARENT_REPORT + '.producer.json.gz'
PARENT_CHECK = 'outputs/quaternary-nogood-step-check-2026-10-09.json'
NEW_SOURCES = ('scripts/quaternary_nogood_chain.py',
               'tests/test_quaternary_nogood_chain.py',
               'scripts/check_quaternary_nogood_chain.py',
               'tests/test_check_quaternary_nogood_chain.py',
               'scripts/validate_quaternary_nogood_chain.py',
               'tests/test_validate_quaternary_nogood_chain.py', PROTOCOL)
RESOURCES = {'whole_soft_seconds': 3600, 'scope_soft_seconds': 1200,
             'scopes': 36, 'step_limit': 44, 'max_new_events': 1584,
             'oracle_node_limit': 200000,
             'deadline_checks': 'between calls; no hard interruption of an individual call'}
SCOPE = ('All thirty-six frozen 2026-10-09 single-step records in original order; '
         'continue each actual retained state, with at most forty-four new events. '
         'Twenty-four active starts and twelve already-terminal observations; no '
         'success/support filter, oracle feedback or future archive guidance. '
         'Persist every complete bounded chain before exact queries. These are '
         'related development continuations, not unseen-family validation.')


def reference(path):
    """Bind artifact bytes using only portable repository-relative paths."""
    path = Path(path).resolve()
    return {'path': path.relative_to(ROOT.resolve()).as_posix(), 'sha256': checksum(path)}


def reference_path(ref):
    """Reject escapes and changed bytes, including references used only for provenance."""
    require(type(ref) is dict and set(ref) == {'path', 'sha256'}, 'reference fields')
    path = (ROOT / ref['path']).resolve()
    path.relative_to(ROOT.resolve())
    same(checksum(path), ref['sha256'], 'artifact byte drift')
    return path


def bound_reference(ref):
    """Parse evidence only after its exact saved bytes have been checked."""
    return read_report(reference_path(ref))


def sources():
    """Preserve 334 ancestor files and freeze six new scripts/tests plus the protocol."""
    old = read_report(ROOT / PARENT)['source_sha256']
    require(len(old) == 334, 'expected 334 ancestor sources')
    for name, expected in old.items():
        same(checksum(ROOT / name), expected, 'frozen source changed: ' + name)
    require(not set(old).intersection(NEW_SOURCES), 'new source duplicates ancestor')
    result = {**old, **{name: checksum(ROOT / name) for name in NEW_SOURCES}}
    require(len(result) == 341, 'expected 341 frozen sources')
    return result


def nested_references(value):
    """Traverse metadata references without reading any exact-status result fields."""
    if type(value) is dict:
        if set(value) == {'path', 'sha256'}:
            yield value
        else:
            for child in value.values():
                yield from nested_references(child)
    elif type(value) is list:
        for child in value:
            yield from nested_references(child)


def census():
    """Consume every parent single-step event, independent of learning or oracle outcomes."""
    parent, report = read_report(ROOT / PARENT), read_report(ROOT / PARENT_REPORT)
    index, checked = read_report(ROOT / PARENT_INDEX), read_report(ROOT / PARENT_CHECK)
    parent_hash = checksum(ROOT / PARENT)
    same([report['manifest_sha256'], report['status'], report['producer']],
         [parent_hash, 'complete', reference(ROOT / PARENT_INDEX)], 'parent report binding')
    same([checked['manifest_sha256'], checked['report_sha256'], checked['source_sha256']],
         [parent_hash, checksum(ROOT / PARENT_REPORT), parent['source_sha256']], 'parent saved check binding')
    same([index['manifest_sha256'], index['status'], index['scopes'],
          index['oracle_calls_before_checkpoint'], index['oracle_feedback']],
         [parent_hash, 'complete', 36, 0, False], 'parent complete barrier')
    old_rows, refs = parent['census']['scopes'], index['checkpoints']
    same([len(old_rows), len(refs)], [36, 36], 'all parent scopes')
    require(len({r['id'] for r in old_rows}) == 36 and len({r['path'] for r in refs}) == 36,
            'duplicate parent identity or shard')
    unique = {canonical(ref): ref for ref in nested_references(parent['census'])}
    for ref in unique.values():
        reference_path(ref)
    rows = []
    for number, (old, ref) in enumerate(zip(old_rows, refs)):
        saved = bound_reference(ref)
        same([saved['id'], saved['input_sha256']], [old['id'], digest(old)], 'parent shard identity')
        seed = saved['event']
        start_status = seed['parent']['status'] if seed['kind'] == 'terminal' else seed['after']['status']
        rows.append({'id': old['id'], 'parent_index': number, 'source': deepcopy(old),
                     'parent_shard': deepcopy(ref), 'seed_step_sha256': digest(seed),
                     'start_status': start_status})
    # All rows remain, including old terminal states. Classification describes
    # the frozen population and cannot select or exclude a continuation.
    same(dict(Counter(row['start_status'] for row in rows)),
         {'underdetermined': 24, 'solved': 12}, 'declared retained starts')
    return {'parent_manifest': reference(ROOT / PARENT),
            'parent_report': reference(ROOT / PARENT_REPORT),
            'parent_producer': reference(ROOT / PARENT_INDEX),
            'parent_check': reference(ROOT / PARENT_CHECK),
            'archive_manifest': deepcopy(parent['census']['archive_manifest']),
            'archive_report': deepcopy(parent['census']['archive_report']), 'scopes': rows}


def declared_counts(population):
    """Keep new continuations distinct from already-completed parent observations."""
    rows = population['scopes']
    return {'scopes': len(rows), 'active_starts': sum(row['start_status'] == 'underdetermined' for row in rows),
            'terminal_starts': sum(row['start_status'] != 'underdetermined' for row in rows),
            'geometry_records': len({r['source']['source']['record_index'] for r in rows}),
            'scenarios': len({(r['source']['source']['record_index'], r['source']['source']['run_index']) for r in rows})}


def prepare(path):
    """Freeze the exact inputs, order, resource bounds and code before formal new chains."""
    require(not Path(path).exists(), 'manifest exists')
    population, frozen = census(), sources()
    result = {'version': VERSION, 'source_sha256': frozen, 'census': population,
              'census_sha256': digest(population), 'counts': declared_counts(population),
              'resources': deepcopy(RESOURCES), 'scope': SCOPE, 'environment': previous.environment(),
              'new_producer_calls_before_freeze': 0, 'oracle_calls_before_freeze': 0,
              'oracle_feedback': False, 'created_at_utc': datetime.now(timezone.utc).isoformat()}
    same(frozen, sources(), 'source drift during freeze')
    write_new(path, result)
    return result['counts']


def bound_manifest(path):
    """Recheck the complete order-preserving census and all frozen source bytes."""
    value, population = read_report(path), census()
    same(value['version'], VERSION, 'manifest version')
    same(value['source_sha256'], sources(), 'source drift')
    same(value['census'], population, 'complete census')
    same([value['census_sha256'], value['counts']], [digest(population), declared_counts(population)], 'census metadata')
    same([value['resources'], value['scope'], value['environment']],
         [RESOURCES, SCOPE, previous.environment()], 'formal contract')
    same([value['new_producer_calls_before_freeze'], value['oracle_calls_before_freeze'], value['oracle_feedback']],
         [0, 0, False], 'freeze ordering')
    return value


def source_case(population, row, cache=None):
    """Reuse the frozen pure source binder; future archived decisions remain outside production."""
    return previous.source_case(population, row['source'], cache)


def parent_seed(row):
    """Load the full actual saved event, never recreate its historical decision."""
    saved = bound_reference(row['parent_shard'])
    same([saved['id'], saved['input_sha256']], [row['id'], digest(row['source'])], 'parent event identity')
    seed = saved['event']
    same(digest(seed), row['seed_step_sha256'], 'full saved seed event')
    status = seed['parent']['status'] if seed['kind'] == 'terminal' else seed['after']['status']
    same(status, row['start_status'], 'actual retained start status')
    return seed


def expected_scope(row, case):
    """Bind only the original historical prefix from which the saved seed actually started."""
    return previous.archive_scope(case, row['source']['source']['event_count'])


def structural_scope(row, case, seed):
    """Continue from seed.after, preserving its full matrix and cumulative commitments."""
    started = time.perf_counter()
    same(seed['parent']['base']['scope'], expected_scope(row, case), 'exact original prefix')
    chain = core.continue_low_color_chain(seed, step_limit=RESOURCES['step_limit'])
    duration(time.perf_counter() - started, RESOURCES['scope_soft_seconds'], 'structural scope time')
    return {'id': row['id'], 'input_sha256': digest(row), 'chain': chain,
            'producer_seconds': time.perf_counter() - started}


def verify_structure(row, case, seed, saved):
    """Replay the exact source, full inherited event and all new chain mutations."""
    require(type(saved) is dict and set(saved) == {'id', 'input_sha256', 'chain', 'producer_seconds'}, 'scope fields')
    same([saved['id'], saved['input_sha256']], [row['id'], digest(row)], 'scope identity')
    duration(saved['producer_seconds'], RESOURCES['scope_soft_seconds'], 'producer scope duration')
    same(saved['chain']['seed_step'], seed, 'complete inherited event')
    same(saved['chain']['step_limit'], RESOURCES['step_limit'], 'chain resource limit')
    scope = expected_scope(row, case)
    same(seed['parent']['base']['scope'], scope, 'source prefix binding')
    checked = audit_low_color_chain(saved['chain'], scope)
    require(checked['passed'] is True, 'independent chain evidence failed')
    return checked


def retained_after(event):
    """Read a retained state's actual document and matrix without rerunning propagation."""
    stage = event['after']
    return {'document': stage['document'], 'relations': stage['closure']['relations'],
            'domains': stage['domains'], 'status': stage['status'], 'commitments': event['commitments_after']}


def actual_prefixes(chain):
    """Enumerate every actual before/after state, preserving repeated audit obligations."""
    current = chain['initial_state']
    yield None, 'initial', current
    for number, event in enumerate(chain['events']):
        yield number, 'before', current
        current = retained_after(event)
        yield number, 'after', current


def requested_queries(case, chain):
    """Build raw-only obligations, using each immediate before matrix as deletion baseline.

    Initial inherited deletions are measured against the root historical base.
    Subsequent trial and after deletions use their actual previous matrix, so
    a later narrowing cannot hide behind a recomputed derived-state baseline.
    """
    names, edges, _ = previous.raw_problem(case, chain['initial_state']['commitments'])
    positions = {name: i for i, name in enumerate(names)}
    queries, keys, obligations = [], {}, []
    def add(kind, index, phase, commitments, literals, expected):
        """Only original anchors, cumulative actual commitments and explicit literals enter E."""
        _, _, fixed = previous.raw_problem(case, commitments)
        for side, color in literals:
            i = positions[side]
            require(i not in fixed or fixed[i] == color, 'query contradicts an actual literal')
            fixed[i] = color
        ordered = [[i, color] for i, color in sorted(fixed.items())]
        key = canonical(ordered)
        if key not in keys:
            keys[key] = len(queries)
            queries.append(ordered)
        obligations.append({'kind': kind, 'event_index': index, 'phase': phase,
                            'literals': deepcopy(literals), 'expected': expected, 'oracle_index': keys[key]})
    def deleted(index, phase, commitments, baseline, final):
        """Audit every unary and unordered pair loss not contradicted by explicit anchors."""
        _, _, fixed = previous.raw_problem(case, commitments)
        require(all(final[i][j] & ~baseline[i][j] == 0 for i in range(len(names)) for j in range(len(names))),
                'retained or conditional relations grew')
        for item in previous.matrix_deletions(names, baseline, final, fixed):
            add(item['kind'], index, phase, commitments, item['literals'], 'unsat')
    current = chain['initial_state']
    add('extendibility', None, 'initial', current['commitments'], [], 'sat')
    root_matrix = chain['seed_step']['parent']['base']['outcome']['relations']
    deleted(None, 'initial', current['commitments'], root_matrix, current['relations'])
    for number, event in enumerate(chain['events']):
        add('extendibility', number, 'before', current['commitments'], [], 'sat')
        if event['kind'] == 'reject':
            add('rejection', number, 'trial', current['commitments'], [event['literal']], 'unsat')
        after = retained_after(event)
        add('extendibility', number, 'after', after['commitments'], [], 'sat')
        side, color = event['literal']
        trial_commitments = {**current['commitments'], side: color}
        deleted(number, 'trial', trial_commitments, current['relations'], event['trial']['closure']['relations'])
        deleted(number, 'after', after['commitments'], current['relations'], after['relations'])
        current = after
    return names, edges, queries, obligations


def joint_information(chain):
    """Measure only differences beyond each standalone structural result under the same input."""
    names = chain['initial_state']['document']['sides']
    result = []
    for number, event in enumerate(chain['events']):
        for phase in ('trial', 'after'):
            stage = event[phase]
            difference = previous.matrix_deletions(names, stage['structural_outcome']['relations'],
                                                   stage['closure']['relations'], {})
            result.append({'event_index': number, 'phase': phase,
                           'unary': sum(d['kind'] == 'unary' for d in difference),
                           'binary': sum(d['kind'] == 'pair' for d in difference)})
    return result


def offline_audit(row, case, seed, saved, evidence=None, whole_deadline=None):
    """Check all actual prefixes and deletions after the complete producer barrier."""
    started = time.perf_counter()
    checked = verify_structure(row, case, seed, saved)
    chain = saved['chain']
    names, edges, queries, obligations = requested_queries(case, chain)
    if evidence is None:
        records = []
        for query in queries:
            if whole_deadline is not None:
                whole_deadline()
            duration(time.perf_counter() - started, RESOURCES['scope_soft_seconds'], 'offline scope time')
            records.append({'anchors': query, 'result': solve_exact(len(names), edges, dict(query),
                            node_limit=RESOURCES['oracle_node_limit'])})
    else:
        require(type(evidence) is dict and set(evidence) == {'id', 'oracle_records', 'obligations', 'steps', 'witnesses', 'summary'},
                'offline evidence fields')
        same(evidence['id'], row['id'], 'offline scope identity')
        records = evidence['oracle_records']
        same(len(records), len(queries), 'raw query coverage')
    for query, record in zip(queries, records):
        require(type(record) is dict and set(record) == {'anchors', 'result'}, 'oracle record fields')
        same(record['anchors'], query, 'raw original query premises')
        same(record['result']['node_limit'], RESOURCES['oracle_node_limit'], 'exact resource declaration')
        require(verify_exact_result(len(names), edges, dict(query), record['result'])['passed'] is True,
                'independent original-edge exact certificate failed')
    counted = [{**item, 'status': records[item['oracle_index']]['result']['status']} for item in obligations]
    actual = {(o['event_index'], o['phase']): o for o in counted if o['kind'] == 'extendibility'}
    steps = []
    for number, event in enumerate(chain['events']):
        before, after = actual[(number, 'before')], actual[(number, 'after')]
        rejected = next((o for o in counted if o['kind'] == 'rejection' and o['event_index'] == number), None)
        steps.append({'event_index': number, 'kind': event['kind'], 'literal': deepcopy(event['literal']),
                      'before_status': before['status'], 'after_status': after['status'],
                      'before_oracle_index': before['oracle_index'], 'after_oracle_index': after['oracle_index'],
                      'rejection_status': rejected['status'] if rejected is not None else None,
                      'rejection_oracle_index': rejected['oracle_index'] if rejected is not None else None,
                      'lost_extendibility': before['status'] == 'sat' and after['status'] == 'unsat'})
    witnesses = []
    for index, phase, state in actual_prefixes(chain):
        item = actual[(index, phase)]
        exact = records[item['oracle_index']]['result']
        retained = None
        if exact['status'] == 'sat':
            colors = exact['witness']
            retained = (all(color in state['domains'][i] for i, color in enumerate(colors))
                        and all(state['relations'][i][j] & (1 << (4 * (a - 1) + b - 1))
                                for i, a in enumerate(colors) for j, b in enumerate(colors)))
        witnesses.append({'event_index': index, 'phase': phase,
                          'oracle_index': item['oracle_index'], 'retained': retained})
    failed = sum(o['status'] != 'unknown' and o['status'] != o['expected'] for o in counted)
    unknown = sum(o['status'] == 'unknown' for o in counted)
    deleted = [o for o in counted if o['kind'] in ('unary', 'pair')]
    first_lost = next((deepcopy(step) for step in steps if step['lost_extendibility']), None)
    prefix_passed = failed == 0 and unknown == 0 and all(w['retained'] is True for w in witnesses)
    completed = chain['final_state']['status'] == 'solved'
    active = chain['initial_state']['status'] == 'underdetermined'
    summary = {'id': row['id'], 'initial_status': chain['initial_state']['status'],
               'final_status': checked['status'], 'stop_reason': chain['stop_reason'],
               'initial_exact_status': actual[(None, 'initial')]['status'],
               'new_events': len(chain['events']), 'new_commits': sum(s['kind'] == 'commit' for s in steps),
               'new_rejections': sum(s['kind'] == 'reject' for s in steps),
               'active_start': active, 'old_terminal_start': not active,
               'new_completed_continuation': active and completed, 'completed': completed,
               'reused_seed_commits': int(seed['kind'] == 'commit'),
               'reused_seed_rejections': int(seed['kind'] == 'reject'),
               'actual_prefix_obligations': len(actual), 'obligations': len(counted), 'oracle_queries': len(queries),
               'failed_obligations': failed, 'unknown_obligations': unknown,
               'unary_deletion_obligations': sum(o['kind'] == 'unary' for o in deleted),
               'binary_deletion_obligations': sum(o['kind'] == 'pair' for o in deleted),
               'verified_unsat_deletions': sum(o['status'] == 'unsat' for o in deleted),
               'unsound_deletions': sum(o['status'] == 'sat' for o in deleted),
               'retained_witnesses': sum(w['retained'] is True for w in witnesses),
               'first_lost_extendibility': first_lost,
               'joint_information': joint_information(chain),
               'prefix_audit_passed': prefix_passed, 'passed': prefix_passed and completed}
    result = {'id': row['id'], 'oracle_records': records, 'obligations': counted,
              'steps': steps, 'witnesses': witnesses, 'summary': summary}
    if evidence is not None:
        same(evidence, result, 'independently recomputed complete scope audit')
    else:
        duration(time.perf_counter() - started, RESOURCES['scope_soft_seconds'], 'offline scope time')
        if whole_deadline is not None:
            whole_deadline()
    return result


def summarize(audits):
    """Separate bounded-run completion, prefix safety, actual continuations and old terminals."""
    rows = [a['summary'] for a in audits]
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


def execute(manifest_path, report_path):
    """Save all bounded chains and their complete index before any new exact query."""
    manifest, report_path = bound_manifest(manifest_path), Path(report_path)
    require(not report_path.exists(), 'report exists')
    index_path = report_path.with_name(report_path.name + '.producer.json.gz')
    directory = report_path.with_name(report_path.name + '.producer')
    require(not index_path.exists() and not directory.exists(), 'producer artifacts exist')
    started, refs, audits, events, cache = time.perf_counter(), [], [], 0, {}
    directory.mkdir(parents=True)
    def whole_deadline():
        """Soft resource exhaustion preserves incomplete evidence and makes no success claim."""
        duration(time.perf_counter() - started, RESOURCES['whole_soft_seconds'], 'whole resource limit: incomplete')
    try:
        for number, row in enumerate(manifest['census']['scopes']):
            whole_deadline()
            print(canonical({'producer_scope_start': number + 1, 'id': row['id']}), flush=True)
            saved = structural_scope(row, source_case(manifest['census'], row, cache), parent_seed(row))
            events += len(saved['chain']['events'])
            require(events <= RESOURCES['max_new_events'], 'total new event bound')
            whole_deadline()
            path = directory / ('%03d.json.gz' % number)
            write_new(path, saved)
            refs.append(reference(path))
            print(canonical({'producer_scope': number + 1, 'id': row['id'], 'events': len(saved['chain']['events']),
                             'stop_reason': saved['chain']['stop_reason']}), flush=True)
        same(manifest['source_sha256'], sources(), 'source drift after production')
        same(manifest['census'], census(), 'parent drift after production')
        producer = {'version': VERSION, 'manifest_sha256': checksum(manifest_path), 'status': 'complete',
                    'checkpoints': refs, 'scopes': len(refs), 'new_events': events,
                    'oracle_calls_before_checkpoint': 0, 'oracle_feedback': False,
                    'producer_seconds': time.perf_counter() - started}
        write_new(index_path, producer)
        # Every chain is now fixed and persisted. No subsequent exact result
        # can influence a choice, rollback, trial order or stopping decision.
        for number, (row, ref) in enumerate(zip(manifest['census']['scopes'], refs)):
            whole_deadline()
            print(canonical({'offline_scope_start': number + 1, 'id': row['id']}), flush=True)
            audited = offline_audit(row, source_case(manifest['census'], row, cache), parent_seed(row),
                                    bound_reference(ref), whole_deadline=whole_deadline)
            audits.append(audited)
            print(canonical({'offline_scope': number + 1, 'id': row['id'],
                             'queries': audited['summary']['oracle_queries'], 'passed': audited['summary']['passed']}), flush=True)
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
    """Replay every new event and saved exact certificate without producer/search reruns."""
    require(not Path(output_path).exists(), 'check output exists')
    manifest, report = bound_manifest(manifest_path), read_report(report_path)
    same([report['version'], report['manifest_sha256'], report['status']],
         [VERSION, checksum(manifest_path), 'complete'], 'report binding')
    producer = bound_reference(report['producer'])
    rows, refs = manifest['census']['scopes'], producer['checkpoints']
    same([producer['version'], producer['manifest_sha256'], producer['status'], producer['scopes'],
          producer['oracle_calls_before_checkpoint'], producer['oracle_feedback']],
         [VERSION, checksum(manifest_path), 'complete', len(rows), 0, False], 'producer complete barrier')
    same([len(refs), len(report['audits'])], [len(rows), len(rows)], 'complete scope coverage')
    require(len({ref['path'] for ref in refs}) == len(refs), 'duplicate checkpoint')
    duration(producer['producer_seconds'], RESOURCES['whole_soft_seconds'], 'producer duration')
    duration(report['total_seconds'], RESOURCES['whole_soft_seconds'], 'whole duration')
    require(producer['producer_seconds'] <= report['total_seconds'] + 1e-6, 'producer time exceeds total')
    audits, cache, events, scope_seconds = [], {}, 0, 0.0
    for number, (row, ref, evidence) in enumerate(zip(rows, refs, report['audits'])):
        print(canonical({'check_scope_start': number + 1, 'id': row['id']}), flush=True)
        saved = bound_reference(ref)
        events += len(saved['chain']['events'])
        scope_seconds += saved['producer_seconds']
        audits.append(offline_audit(row, source_case(manifest['census'], row, cache), parent_seed(row), saved, evidence))
        print(canonical({'checked_scope': number + 1, 'id': row['id'], 'passed': audits[-1]['summary']['passed']}), flush=True)
    same(producer['new_events'], events, 'new event count')
    require(events <= RESOURCES['max_new_events'], 'event bound')
    require(scope_seconds <= producer['producer_seconds'] + 1e-6, 'scope times exceed producer time')
    summary = summarize(audits)
    same([report['summary'], report['passed']], [summary, summary['passed']], 'complete recomputed summary')
    same(manifest['source_sha256'], sources(), 'source drift during saved check')
    same(manifest['census'], census(), 'parent drift during saved check')
    result = {'version': VERSION, 'manifest_sha256': checksum(manifest_path),
              'report_sha256': checksum(report_path), 'source_sha256': manifest['source_sha256'],
              'evidence_checked': True, 'passed': summary['passed'], 'summary': summary,
              'producer_reruns': 0, 'exact_solver_reruns': 0,
              'oracle_evidence': 'original separator edges and raw anchors, cumulative actual commitments, explicit audit literals only'}
    write_new(output_path, result)
    return result


def main():
    """Expose exclusive freeze, structural/offline run and certificate-only saved checking."""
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
    result = (prepare(args.output) if args.command == 'prepare' else execute(args.manifest, args.output)
              if args.command == 'run' else check(args.manifest, args.report, args.output))
    print(canonical(result))


if __name__ == '__main__':
    main()
