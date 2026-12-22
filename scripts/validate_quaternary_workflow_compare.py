"""Compare two complete fresh workflows, changing only paired JSON comparison.

Both modes run the same frozen coloring algorithms and retain full old-format
evidence. The canonical mode constructs an immutable expectation inside each
measured group and independently compares every actual return. Rule, online,
and saved verification continue to use the original strict JSON functions.
One legacy workflow followed by one canonical workflow is exploratory timing,
not a repeated or order-balanced estimate of general performance.
"""

from argparse import ArgumentParser
from datetime import datetime, timezone
from pathlib import Path
from copy import deepcopy
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts import validate_quaternary_canonical_compare as canonical
from scripts.quaternary_canonical_compare import FrozenJSONExpectation

cost, owned = canonical.cost, canonical.owned
from scripts.quaternary_stage_timer import TimerLedger, verify as verify_ledger

VERSION = 'quaternary-workflow-compare-v1'
PROTOCOL = 'docs/QUATERNARY_WORKFLOW_COMPARE_PROTOCOL-2026-10-04.md'
CANONICAL_PATHS = tuple('outputs/quaternary-canonical-compare-' + suffix for suffix in (
    'manifest-2026-10-04.json.gz', '2026-10-04.json.gz', 'check-2026-10-04.json',
    'independent-review-2026-10-04.json', 'timer-metadata-note-2026-10-04.json'))
PARENT_PATHS = cost.PARENT_PATHS
INPUT_PATHS = CANONICAL_PATHS + PARENT_PATHS
NEW_SOURCES = ('scripts/validate_quaternary_workflow_compare.py',
               'tests/test_validate_quaternary_workflow_compare.py', PROTOCOL)
MODES = ('legacy', 'canonical')
MODE_PLAN = {'order': list(MODES), 'complete_workflows_per_mode': 1,
             'purpose': 'exploratory integration timing; no balanced-order or repeated-run estimate'}
SCOPE = ('Fresh sequential replay in legacy then canonical mode, one complete workflow per mode. '
         'Only paired expectation construction and four actual comparisons differ. '
         'Entry binding, atomic evidence publication and one original saved check are included. '
         'Imports, prepare, tests, UTC metadata, terminal ledger materialization, outer receipt '
         'construction/publication and later independent checks are excluded. '
         'No warmup, profiling, added cross-group cache, resumption or new oracle searches.')
same, require, digest = owned.same, owned.require, owned.digest
read_report, checksum = owned.read_report, owned.checksum
write_atomic, reference, bound_reference = owned.write_atomic, owned.reference, owned.bound_reference


def environment():
    """Disclose outer integer-nanosecond and inner legacy seconds clocks separately."""
    return {**owned.environment(), 'wall_timer': 'time.perf_counter_ns',
            'algorithm_call_timer': 'time.perf_counter'}


def sources():
    """Preserve all 312 sources and freeze this explicit two-mode integration."""
    old = canonical.sources()
    same(old, read_report(ROOT / CANONICAL_PATHS[0])['source_sha256'], '312 source ancestry')
    result = {**old, **{name: checksum(ROOT / name) for name in NEW_SOURCES}}
    require(len(result) == 315, 'workflow comparison source count')
    return result


def input_hashes():
    """Bind five completed local-comparison receipts and three owned receipts."""
    return {name: checksum(ROOT / name) for name in INPUT_PATHS}


def parent():
    """Check ancestor bytes once and bind the independently reviewed local result."""
    # This recursively validates the old owned declarations and all old source
    # bytes. Reopening the already bound owned manifest below is parsing only.
    cm = canonical.bound_manifest(ROOT / CANONICAL_PATHS[0])
    report, checked, independent, note = [read_report(ROOT / name) for name in CANONICAL_PATHS[1:]]
    mh, rh = [checksum(ROOT / name) for name in CANONICAL_PATHS[:2]]
    same([value['manifest_sha256'] for value in (report, checked, independent, note)],
         [mh] * 4, 'canonical manifest bindings')
    same([value['report_sha256'] for value in (checked, independent, note)],
         [rh] * 3, 'canonical report bindings')
    same(independent['check_sha256'], checksum(ROOT / CANONICAL_PATHS[2]), 'independent check binding')
    same(checked['source_sha256'], cm['source_sha256'], 'canonical checked sources')
    for value in (checked, independent):
        require(value['passed'] is True, 'canonical prior check incomplete')
        same(value['counts'], cm['counts'], 'canonical prior checked population')
    require(all(checked.get(key) is True for key in ('all_complete_saved_outputs_equal',
        'all_hashes_preserved', 'coverage_and_recorded_timings_verified')), 'canonical check claims')
    require(all(independent.get(key) is True for key in (
        'all_frozen_sources_and_direct_input_bytes_verified',
        'all_complete_saved_expected_actual_bodies_equal',
        'all_scene_diagnostic_and_rule_identities_and_input_hashes_verified',
        'two_repetition_ABBA_and_all_return_hashes_verified')), 'independent check claims')
    same(checksum(ROOT / independent['review_script']), independent['review_script_sha256'],
         'independent script byte binding')
    same([note['actual_timer'], note['actual_duration_unit'], note['historical_clock_remeasurements']],
         ['time.perf_counter_ns', 'integer nanoseconds', 0], 'prior clock clarification')
    same(note['source_sha256'], cm['source_sha256'][note['source']], 'prior clarified source')
    refs = report['checkpoints'] + report['rule_checkpoints']
    same(len(refs), len(cm['records']) + len(cm['rules']), 'canonical metadata coverage')
    same({ref['path']: ref['sha256'] for ref in refs}, independent['new_metadata_byte_hashes'],
         'canonical independently checked metadata')
    require(len({ref['path'] for ref in refs}) == len(refs), 'unique canonical metadata')
    for ref in refs:
        same(checksum(ROOT / ref['path']), ref['sha256'], 'canonical metadata byte binding')
    old = read_report(ROOT / PARENT_PATHS[0])
    same(checksum(ROOT / PARENT_PATHS[0]), cm['parent_manifest_sha256'], 'owned parent bytes')
    same(old['counts'], cm['counts'], 'owned population inheritance')
    same([digest(row) for row in old['records']],
         [row['parent_record_sha256'] for row in cm['records']], 'owned declaration inheritance')
    return old


def prepare(path):
    """Freeze scope and all source/input hashes before any formal evaluation."""
    require(not path.exists(), 'manifest exists')
    before, inputs = sources(), input_hashes()
    old = parent()
    result = {'schema_version': 1, 'version': VERSION, 'source_sha256': before,
              'input_sha256': inputs, 'counts': old['counts'], 'resources': owned.RESOURCES,
              'environment': environment(), 'scope': SCOPE, 'mode_plan': MODE_PLAN,
              'records_sha256': digest(old['records']), 'rules_sha256': digest(old['rules']),
              'phase_order_sha256': digest(phase_order(old)),
              'formal_algorithm_calls_before_freeze': 0, 'oracle_searches': 0,
              'created_at_utc': datetime.now(timezone.utc).isoformat()}
    same(before, sources(), 'source drift during prepare')
    same(inputs, input_hashes(), 'input drift during prepare')
    write_atomic(path, result)
    return result['counts']


def bound_manifest(path):
    """Bind the new measurement contract and frozen old algorithm contract."""
    manifest = read_report(path)
    same([manifest['schema_version'], manifest['version']], [1, VERSION], 'cost schema')
    same(manifest['source_sha256'], sources(), 'cost source drift')
    same(manifest['input_sha256'], input_hashes(), 'cost input drift')
    same([manifest['resources'], manifest['scope'], manifest['mode_plan']],
         [owned.RESOURCES, SCOPE, MODE_PLAN], 'workflow comparison contract')
    same([manifest['formal_algorithm_calls_before_freeze'], manifest['oracle_searches']], [0, 0], 'freeze activity')
    old = parent()
    same(manifest['counts'], old['counts'], 'inherited population')
    same([manifest['records_sha256'], manifest['rules_sha256']],
         [digest(old['records']), digest(old['rules'])], 'inherited declarations')
    same(manifest['phase_order_sha256'], digest(phase_order(old)), 'phase order declaration')
    same(manifest['environment'], environment(), 'measurement environment changed')
    return manifest, old, checksum(path), checksum(ROOT / PARENT_PATHS[0])


# Delegate unchanged operations to their frozen implementations.
timed_call, compare_hash = cost.timed_call, cost.compare_hash


def paired(ledger, kind, old, new, expected, parity, mode):
    """Preserve AB/BA, full comparisons and trace lifetime from the old harness."""
    timings, first_new = [], None
    require(mode in MODES, 'unknown comparison mode')
    # Construction stays inside the same expected-hash phase in both modes.
    # A fresh snapshot belongs only to this group; no cross-group cache exists.
    expectation = ledger.measure('paired_expected_hash',
        digest if mode == 'legacy' else FrozenJSONExpectation, expected)
    expected_hash = expectation if mode == 'legacy' else expectation.sha256
    for repeat in range(owned.RESOURCES['paired_repetitions']):
        order = ['old', 'new'] if (repeat + parity) % 2 == 0 else ['new', 'old']
        record = {'repeat': repeat, 'order': order}
        for name in order:
            # Releasing a preceding trace stays outside algorithm call timers.
            outcome = None
            stage = kind + ('_old' if name == 'old' else '_owned')
            outcome, seconds = ledger.measure(stage, timed_call, old if name == 'old' else new)
            record[name + '_seconds'] = seconds
            context = {'implementation': name, 'repeat': repeat, 'parity': parity}
            if mode == 'legacy':
                value = ledger.measure('paired_compare_hash', compare_hash,
                    outcome, expected, expected_hash, context)
            else:
                value = ledger.measure('paired_compare_hash', expectation.compare, outcome, context)
            record[name + '_sha256'] = value
            if name == 'new' and first_new is None:
                first_new = outcome
        timings.append(record)
    return first_new, timings


def run_drawing(ledger, manifest, row, number, mode):
    """Reuse the complete archive context; clocks do not enter inference code."""
    original, diagnostics = ledger.measure('archive_context', owned.context, manifest, row)
    runs = []
    for j, entry in enumerate(original):
        raw = entry['raw_document']
        kwargs = {'geometry': row['geometry'], 'decision_limit': owned.RESOURCES['decision_limit'],
                  'probe_limit': owned.RESOURCES['probe_limit']}
        result, timings = paired(ledger, 'production',
            lambda: owned.previous.solve_prefilter_triangle_saturation(raw, **kwargs),
            lambda: owned.solve_owned_triangle_saturation(raw, **kwargs), entry['result'], number + j, mode)
        item = {'scenario': entry['scenario'], 'result': result, 'timings': timings,
                'copy_counts': owned.copy_counts(result, producer=True), 'diagnostics': []}
        for k, old in enumerate(diagnostics.get(entry['scenario'], [])):
            document = old['input']
            outcome, times = paired(ledger, 'diagnostic',
                lambda: owned.previous.propagate_prefilter_contacts(document),
                lambda: owned.propagate_owned_contacts(document), old['outcome'], number + j + k, mode)
            item['diagnostics'].append({'index': k, 'input_sha256': digest(document), 'outcome': outcome,
                'timings': times, 'copy_counts': owned.copy_counts(outcome, producer=False)})
        runs.append(item)
    return {'key': row['key'], 'runs': runs}


rule_record, rule_batch = cost.rule_record, cost.rule_batch


def drift(manifest):
    """Rehash all frozen instrumentation, algorithm sources and direct inputs."""
    same(manifest['source_sha256'], sources(), 'source drift during measurement')
    same(manifest['input_sha256'], input_hashes(), 'input drift during measurement')


output_paths = cost.output_paths
expected_counts, phase_order = cost.expected_counts, cost.phase_order


def verify_cost(receipt, manifest, paired_report):
    """Check the new contract then reuse the frozen complete accounting checker."""
    same(receipt['scope'], SCOPE, 'receipt scope')
    require(receipt['mode'] in MODES, 'receipt comparison mode')
    same(receipt['mode_plan'], MODE_PLAN, 'receipt mode plan')
    same(receipt['environment'], manifest['environment'], 'receipt environment')
    same(receipt['environment'], environment(), 'current environment')
    same(receipt['resources'], manifest['resources'], 'receipt resources')
    start, end = (datetime.fromisoformat(receipt[key]) for key in ('started_at_utc', 'finished_at_utc'))
    require(start.utcoffset() == end.utcoffset() == timezone.utc.utcoffset(start), 'UTC metadata timezone')
    require(start <= end, 'UTC metadata ordering')
    same([receipt['started_at_utc'], receipt['finished_at_utc']],
         [start.isoformat(), end.isoformat()], 'UTC metadata canonical format')
    return cost.verify_cost({**receipt, 'scope': cost.SCOPE}, manifest, paired_report)


def execute(manifest_path, output, mode):
    """Fresh, single-worker measurement with full old-format atomic evidence."""
    require(mode in MODES, 'unknown comparison mode')
    paired_path, saved_check, directory = output_paths(output)
    require(not any(p.exists() for p in (output, paired_path, saved_check, directory)),
            'fresh output paths required; use a new name after interruption')
    started_at_utc = datetime.now(timezone.utc).isoformat()
    ledger = TimerLedger()
    mh = None
    refs, rule_refs, compacts, rule_summaries = [], [], [], []
    try:
        # An entry failure is still associated with the submitted manifest bytes.
        mh = checksum(manifest_path)
        manifest, old, mh, parent_mh = ledger.measure('entry_binding', bound_manifest, manifest_path)
        main_start = ledger.snapshot()['wall_ns']
        for number, row in enumerate(old['records']):
            result = run_drawing(ledger, old, row, number, mode)
            ledger.measure('online_drawing_verify', owned.verify_drawing, old, row, result, number)
            path = directory / f'{number:03d}-{row["key"][:12]}.json.gz'
            saved = {'manifest_sha256': parent_mh, 'record_sha256': digest(row), 'result': result}
            ledger.measure('checkpoint_write', write_atomic, path, saved)
            refs.append(ledger.measure('checkpoint_reference_hash', reference, path))
            compacts.append(owned.compact(result))
            if (number + 1) % 25 == 0 or number + 1 == len(old['records']):
                print(json.dumps({'completed_drawings': number + 1, 'total': len(old['records'])}), flush=True)
        size = owned.RESOURCES['rule_batch_size']
        for offset in range(0, len(old['rules']), size):
            batch = old['rules'][offset:offset + size]
            rows = rule_batch(ledger, batch)
            ledger.measure('online_rule_verify', owned.verify_rules, batch, rows)
            path = directory / f'rules-{offset:05d}.json.gz'
            saved = {'manifest_sha256': parent_mh, 'input_sha256': digest(batch), 'rows': rows}
            ledger.measure('checkpoint_write', write_atomic, path, saved)
            rule_refs.append(ledger.measure('checkpoint_reference_hash', reference, path))
            rule_summaries.extend(owned.compact_rules(rows))
            print(json.dumps({'completed_rule_cases': offset + len(batch), 'total': len(old['rules'])}), flush=True)
        ledger.measure('final_binding', drift, manifest)
        summary = ledger.measure('summary', owned.summary, compacts, rule_summaries)
        main_end = ledger.snapshot()['wall_ns']
        paired_report = {'schema_version': 1, 'version': owned.VERSION, 'manifest_sha256': parent_mh,
            'checkpoints': refs, 'rule_checkpoints': rule_refs, 'summary': summary,
            'execution': {'workers': 1, 'resumed_drawings': 0, 'resumed_rule_batches': 0,
                'wall_seconds': (main_end - main_start) / 1e9, 'environment': owned.environment(),
                'new_oracle_searches': 0, 'timing_scope': owned.TIMING_SCOPE}}
        ledger.measure('paired_report_write', write_atomic, paired_path, paired_report)
        ledger.measure('saved_check', owned.check, ROOT / PARENT_PATHS[0], paired_path, saved_check)
        outputs = {'paired_report': ledger.measure('artifact_reference_hash', reference, paired_path),
                   'saved_check': ledger.measure('artifact_reference_hash', reference, saved_check)}
        ledger.measure('post_check_binding', drift, manifest)
        clock = ledger.finish()
        finished_at_utc = datetime.now(timezone.utc).isoformat()
        receipt = {'schema_version': 1, 'version': VERSION, 'manifest_sha256': mh,
            'source_sha256': manifest['source_sha256'], 'input_sha256': manifest['input_sha256'],
            'counts': manifest['counts'], 'scope': SCOPE, 'outputs': outputs, 'ledger': clock,
            'mode': mode, 'mode_plan': MODE_PLAN, 'environment': environment(),
            'resources': manifest['resources'], 'started_at_utc': started_at_utc,
            'finished_at_utc': finished_at_utc,
            'main_interval': {'start_ns': main_start, 'end_ns': main_end},
            'algorithm_calls': {'production': 4 * manifest['counts']['scenes'],
                'diagnostic': 4 * manifest['counts']['diagnostics'], 'rule': 2 * manifest['counts']['rule_cases'], 'oracle': 0}}
        verify_cost(receipt, manifest, paired_report)
        write_atomic(output, receipt)
    except BaseException as error:
        # Preserve partial evidence and phase failures, never publish a success.
        owned.previous.record_failure(directory, mh, {'measurement': VERSION, 'mode': mode, 'ledger': ledger.snapshot()}, error)
        raise
    return {'mode': mode, 'wall_seconds': clock['wall_ns'] / 1e9, 'main_seconds': paired_report['execution']['wall_seconds'],
            'stages': clock['stages'], 'unassigned_ns': clock['unassigned_ns']}


def check(manifest_path, report_path, output):
    """Recheck complete evidence with the old checker and reconstruct cost sums."""
    require(not output.exists(), 'cost check exists')
    evidence_path = output.with_name(output.stem + '-evidence.json')
    require(not evidence_path.exists(), 'evidence check exists')
    manifest, _, mh, parent_mh = bound_manifest(manifest_path)
    receipt = read_report(report_path)
    same([receipt['schema_version'], receipt['version'], receipt['manifest_sha256']], [1, VERSION, mh], 'receipt binding')
    paired_report = bound_reference(receipt['outputs']['paired_report'])
    saved = bound_reference(receipt['outputs']['saved_check'])
    same([paired_report['manifest_sha256'], saved['manifest_sha256']], [parent_mh, parent_mh], 'evidence parent')
    same(saved['report_sha256'], receipt['outputs']['paired_report']['sha256'], 'saved report binding')
    require(saved['passed'] is True, 'saved check incomplete')
    ledger = verify_cost(receipt, manifest, paired_report)
    owned.check(ROOT / PARENT_PATHS[0], ROOT / receipt['outputs']['paired_report']['path'], evidence_path)
    drift(manifest)
    result = {'passed': True, 'manifest_sha256': mh, 'report_sha256': checksum(report_path),
              'source_sha256': manifest['source_sha256'], 'counts': manifest['counts'],
              'mode': receipt['mode'], 'environment': receipt['environment'],
              'resources': receipt['resources'],
              'evidence_check': reference(evidence_path), 'exclusive_accounting_verified': True,
              'phase_counts_verified': True, 'full_evidence_rechecked': True,
              'wall_ns': ledger['wall_ns'], 'measured_ns': ledger['measured_ns'],
              'unassigned_ns': ledger['unassigned_ns'], 'algorithm_reruns': 0, 'oracle_searches': 0,
              'scope': 'Saved full outputs and recorded timing arithmetic; no clock remeasurement.'}
    write_atomic(output, result)
    return {k: v for k, v in result.items() if k != 'source_sha256'}

def without_timing(value):
    """Remove only known paired call seconds, preserving identically named science fields."""
    result = deepcopy(value)
    # Rule shards have no nondeterministic paired clocks and remain untouched.
    if 'result' in result and 'runs' in result['result']:
        for run in result['result']['runs']:
            groups = [run['timings']] + [item['timings'] for item in run['diagnostics']]
            for group in groups:
                for repetition in group:
                    del repetition['old_seconds']
                    del repetition['new_seconds']
    return result


def compare(manifest_path, legacy_report, canonical_report, legacy_check, canonical_check, output):
    """Bind both full checks, compare full bodies, and summarize recorded timing."""
    require(not output.exists(), 'comparison exists')
    paths = [legacy_report, canonical_report, legacy_check, canonical_check]
    require(len({path.resolve() for path in paths}) == len(paths), 'distinct mode artifact paths')
    manifest, old, mh, parent_mh = bound_manifest(manifest_path)
    receipts, pairs, checks = [], [], []
    for mode, report_path, check_path in zip(MODES, paths[:2], paths[2:]):
        receipt, checked = read_report(report_path), read_report(check_path)
        same([receipt['schema_version'], receipt['version'], receipt['manifest_sha256'], receipt['mode']],
             [1, VERSION, mh, mode], 'comparison receipt binding')
        same([checked['manifest_sha256'], checked['report_sha256'], checked['mode']],
             [mh, checksum(report_path), mode], 'comparison check binding')
        require(all(checked.get(key) is True for key in ('passed', 'exclusive_accounting_verified',
            'phase_counts_verified', 'full_evidence_rechecked')), 'comparison check incomplete')
        same([checked['source_sha256'], checked['counts'], checked['environment'], checked['resources']],
             [manifest['source_sha256'], manifest['counts'], manifest['environment'], manifest['resources']],
             'comparison check contract')
        pair = bound_reference(receipt['outputs']['paired_report'])
        saved = bound_reference(receipt['outputs']['saved_check'])
        evidence = bound_reference(checked['evidence_check'])
        same(pair['manifest_sha256'], parent_mh, 'comparison paired parent')
        for verification in (saved, evidence):
            require(verification['passed'] is True, 'comparison full check incomplete')
            same([verification['manifest_sha256'], verification['report_sha256']],
                 [parent_mh, receipt['outputs']['paired_report']['sha256']], 'comparison full check binding')
        ledger = verify_cost(receipt, manifest, pair)
        same([checked[key] for key in ('wall_ns', 'measured_ns', 'unassigned_ns')],
             [ledger[key] for key in ('wall_ns', 'measured_ns', 'unassigned_ns')], 'comparison check arithmetic')
        receipts.append(receipt)
        pairs.append(pair)
        checks.append(checked)
    require(datetime.fromisoformat(receipts[0]['finished_at_utc']) <=
            datetime.fromisoformat(receipts[1]['started_at_utc']), 'declared legacy then canonical UTC order')
    # Scientific fields and each returned fingerprint survive; only measured
    # call durations are removed from otherwise complete checkpoint bodies.
    for key in ('checkpoints', 'rule_checkpoints'):
        expected = len(old['records']) if key == 'checkpoints' else (
            len(old['rules']) + owned.RESOURCES['rule_batch_size'] - 1) // owned.RESOURCES['rule_batch_size']
        same([len(pair[key]) for pair in pairs], [expected, expected], 'comparison checkpoint coverage')
        for left, right in zip(pairs[0][key], pairs[1][key]):
            same(without_timing(bound_reference(left)), without_timing(bound_reference(right)),
                 'full mode output equality')
    metrics = {}
    totals = [receipt['ledger'] for receipt in receipts]
    metrics['workflow_wall'] = [row['wall_ns'] for row in totals]
    metrics['main_interval'] = [r['main_interval']['end_ns'] - r['main_interval']['start_ns'] for r in receipts]
    metrics['paired_comparison'] = [sum(row['stages'][key]['elapsed_ns'] for key in
        ('paired_expected_hash', 'paired_compare_hash')) for row in totals]
    metrics['saved_check'] = [row['stages']['saved_check']['elapsed_ns'] for row in totals]
    metrics['unassigned'] = [row['unassigned_ns'] for row in totals]
    summary = {key: {'legacy_ns': left, 'canonical_ns': right,
                    'canonical_over_legacy': right / left if left else None,
                    'reduction_fraction': 1 - right / left if left else None}
               for key, (left, right) in metrics.items()}
    drift(manifest)
    result = {'schema_version': 1, 'version': VERSION, 'passed': True, 'manifest_sha256': mh,
        'source_sha256': manifest['source_sha256'], 'input_sha256': manifest['input_sha256'],
        'counts': manifest['counts'], 'mode_plan': MODE_PLAN, 'environment': environment(),
        'reports': {mode: reference(path) for mode, path in zip(MODES, paths[:2])},
        'checks': {mode: reference(path) for mode, path in zip(MODES, paths[2:])},
        'summary': summary, 'all_complete_mode_outputs_equal_except_call_timing': True,
        'algorithm_reruns': 0, 'oracle_searches': 0,
        'scope': 'One fixed-order pair of full workflows; saved evidence and clock arithmetic only. '
                 'UTC metadata checks declared order, not historical clock authenticity.'}
    write_atomic(output, result)
    return {key: value for key, value in result.items() if key not in ('source_sha256', 'input_sha256')}


def main():
    """Separate freeze, two fresh runs, old saved checking, and comparison."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=('prepare', 'run', 'check', 'compare'))
    parser.add_argument('--manifest', type=Path, required=True)
    parser.add_argument('--mode', choices=MODES)
    parser.add_argument('--report', type=Path)
    parser.add_argument('--output', type=Path)
    for flag in ('legacy-report', 'canonical-report', 'legacy-check', 'canonical-check'):
        parser.add_argument('--' + flag, type=Path)
    args = parser.parse_args()
    if args.command == 'prepare':
        result = prepare(args.manifest)
    elif args.command == 'run':
        require(args.output is not None and args.mode is not None, 'run needs --output and --mode')
        result = execute(args.manifest, args.output, args.mode)
    elif args.command == 'check':
        require(args.report is not None and args.output is not None, 'check needs --report and --output')
        result = check(args.manifest, args.report, args.output)
    else:
        values = [args.legacy_report, args.canonical_report, args.legacy_check, args.canonical_check, args.output]
        require(all(value is not None for value in values), 'compare needs both reports, checks and --output')
        result = compare(args.manifest, *values)
    print(json.dumps(result, ensure_ascii=False, indent=2), flush=True)


if __name__ == '__main__':
    main()
