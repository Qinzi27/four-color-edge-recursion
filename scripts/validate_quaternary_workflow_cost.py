"""Locate whole-workflow costs without changing the frozen owned algorithm.

Explicit, non-nested phase clocks leave the old verification functions intact.
Archive context and online verification include both reading and comparison;
their durations are never described as pure I/O. An owned-format evidence report
is checked by the original saved checker before this outer receipt is published.
"""

from argparse import ArgumentParser
from datetime import datetime, timezone
from pathlib import Path
from time import perf_counter
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts import validate_quaternary_triangle_saturation_owned as owned
from scripts.quaternary_stage_timer import TimerLedger, verify as verify_ledger

VERSION = 'quaternary-workflow-cost-v1'
PROTOCOL = 'docs/QUATERNARY_WORKFLOW_COST_PROTOCOL-2026-10-04.md'
PARENT_PATHS = (
    'outputs/quaternary-triangle-saturation-owned-manifest-2026-10-03.json.gz',
    'outputs/quaternary-triangle-saturation-owned-2026-10-03.json.gz',
    'outputs/quaternary-triangle-saturation-owned-check-2026-10-03.json',
)
NEW_SOURCES = ('scripts/quaternary_stage_timer.py', 'tests/test_quaternary_stage_timer.py',
               'scripts/validate_quaternary_workflow_cost.py',
               'tests/test_validate_quaternary_workflow_cost.py', PROTOCOL)
SCOPE = ('Fresh sequential replay of the owned paired validation workload, including entry '
         'binding, atomic evidence publication and one original saved check. Excludes imports, '
         'prepare, project tests, terminal ledger materialization, cost-receipt construction, '
         'self-check/publication and later independent checks. '
         'No profiling, work_log, warmup calls, added application cache, resumption or new oracle searches.')
same, require, digest = owned.same, owned.require, owned.digest
read_report, checksum = owned.read_report, owned.checksum
write_atomic, reference, bound_reference = owned.write_atomic, owned.reference, owned.bound_reference


def sources():
    """Bind all 302 old source bytes and five new instrumentation sources."""
    old = owned.sources()
    same(old, read_report(ROOT / PARENT_PATHS[0])['source_sha256'], 'owned source freeze')
    result = {**old, **{name: checksum(ROOT / name) for name in NEW_SOURCES}}
    require(len(result) == 307, 'workflow source count')
    return result


def input_hashes():
    """Pin the completed owned experiment without copying or replacing it."""
    return {name: checksum(ROOT / name) for name in PARENT_PATHS}


def parent():
    """Rebuild the owned declarations and bind the already completed receipts."""
    manifest = owned.bound_manifest(ROOT / PARENT_PATHS[0])
    report, check = [read_report(ROOT / name) for name in PARENT_PATHS[1:]]
    mh = checksum(ROOT / PARENT_PATHS[0])
    same([report['manifest_sha256'], check['manifest_sha256']], [mh, mh], 'owned manifest binding')
    same(check['report_sha256'], checksum(ROOT / PARENT_PATHS[1]), 'owned report binding')
    same(check['source_sha256'], manifest['source_sha256'], 'owned check sources')
    same(check['counts'], manifest['counts'], 'owned checked population')
    require(all(check.get(k) is True for k in ('passed', 'all_producer_outputs_exactly_equal',
        'all_conditional_outputs_exactly_equal', 'all_rule_regression_outputs_exactly_equal',
        'outer_copy_arithmetic_verified')), 'owned archive incomplete')
    return manifest


def prepare(path):
    """Freeze scope and all source/input hashes before any formal evaluation."""
    require(not path.exists(), 'manifest exists')
    before, inputs = sources(), input_hashes()
    old = parent()
    result = {'schema_version': 1, 'version': VERSION, 'source_sha256': before,
              'input_sha256': inputs, 'counts': old['counts'], 'resources': owned.RESOURCES,
              'environment': owned.environment(), 'scope': SCOPE,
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
    same([manifest['resources'], manifest['scope']], [owned.RESOURCES, SCOPE], 'cost scope')
    same([manifest['formal_algorithm_calls_before_freeze'], manifest['oracle_searches']], [0, 0], 'freeze activity')
    old = parent()
    same(manifest['counts'], old['counts'], 'inherited population')
    same([manifest['records_sha256'], manifest['rules_sha256']],
         [digest(old['records']), digest(old['rules'])], 'inherited declarations')
    same(manifest['phase_order_sha256'], digest(phase_order(old)), 'phase order declaration')
    same(manifest['environment'], owned.environment(), 'measurement environment changed')
    return manifest, old, checksum(path), checksum(ROOT / PARENT_PATHS[0])


def timed_call(function):
    """Retain the old call-only seconds inside the coarser nanosecond phase."""
    start = perf_counter()
    result = function()
    return result, perf_counter() - start


def compare_hash(actual, expected, expected_hash, context):
    """Compare every output field and retain a replayable first disagreement."""
    owned.previous.equal_output(actual, expected, context)
    value = digest(actual)
    same(value, expected_hash, 'paired output hash')
    return value


def paired(ledger, kind, old, new, expected, parity):
    """Preserve AB/BA, full comparisons and trace lifetime from the old harness."""
    timings, first_new = [], None
    expected_hash = ledger.measure('paired_expected_hash', digest, expected)
    for repeat in range(owned.RESOURCES['paired_repetitions']):
        order = ['old', 'new'] if (repeat + parity) % 2 == 0 else ['new', 'old']
        record = {'repeat': repeat, 'order': order}
        for name in order:
            # Releasing a preceding trace stays outside algorithm call timers.
            outcome = None
            stage = kind + ('_old' if name == 'old' else '_owned')
            outcome, seconds = ledger.measure(stage, timed_call, old if name == 'old' else new)
            record[name + '_seconds'] = seconds
            record[name + '_sha256'] = ledger.measure('paired_compare_hash', compare_hash,
                outcome, expected, expected_hash, {'implementation': name, 'repeat': repeat, 'parity': parity})
            if name == 'new' and first_new is None:
                first_new = outcome
        timings.append(record)
    return first_new, timings


def run_drawing(ledger, manifest, row, number):
    """Reuse the complete archive context; clocks do not enter inference code."""
    original, diagnostics = ledger.measure('archive_context', owned.context, manifest, row)
    runs = []
    for j, entry in enumerate(original):
        raw = entry['raw_document']
        kwargs = {'geometry': row['geometry'], 'decision_limit': owned.RESOURCES['decision_limit'],
                  'probe_limit': owned.RESOURCES['probe_limit']}
        result, timings = paired(ledger, 'production',
            lambda: owned.previous.solve_prefilter_triangle_saturation(raw, **kwargs),
            lambda: owned.solve_owned_triangle_saturation(raw, **kwargs), entry['result'], number + j)
        item = {'scenario': entry['scenario'], 'result': result, 'timings': timings,
                'copy_counts': owned.copy_counts(result, producer=True), 'diagnostics': []}
        for k, old in enumerate(diagnostics.get(entry['scenario'], [])):
            document = old['input']
            outcome, times = paired(ledger, 'diagnostic',
                lambda: owned.previous.propagate_prefilter_contacts(document),
                lambda: owned.propagate_owned_contacts(document), old['outcome'], number + j + k)
            item['diagnostics'].append({'index': k, 'input_sha256': digest(document), 'outcome': outcome,
                'timings': times, 'copy_counts': owned.copy_counts(outcome, producer=False)})
        runs.append(item)
    return {'key': row['key'], 'runs': runs}


def rule_record(case, baseline, outcome):
    """Retain both complete rule traces, identity hashes and direct-copy counts."""
    owned.previous.equal_output(outcome, baseline, {'rule_case': case['id']})
    return {'id': case['id'], 'input_sha256': digest(case['document']),
            'source_case_sha256': case['source_case_sha256'], 'baseline': baseline, 'outcome': outcome,
            'baseline_sha256': digest(baseline), 'outcome_sha256': digest(outcome),
            'copy_counts': owned.copy_counts(outcome, producer=False)}


def rule_batch(ledger, cases):
    """Measure the old untimed regression work; preserve its old-then-new order."""
    rows = []
    for case in cases:
        baseline = ledger.measure('rule_old', owned.previous.propagate_prefilter_contacts, case['document'])
        outcome = ledger.measure('rule_owned', owned.propagate_owned_contacts, case['document'])
        rows.append(ledger.measure('rule_compare_hash', rule_record, case, baseline, outcome))
    return rows


def drift(manifest):
    """Rehash all frozen instrumentation, algorithm sources and direct inputs."""
    same(manifest['source_sha256'], sources(), 'source drift during measurement')
    same(manifest['input_sha256'], input_hashes(), 'input drift during measurement')


def output_paths(output):
    """Derive new sibling outputs; none may overwrite an existing artifact."""
    stem = output.name.removesuffix('.gz').removesuffix('.json')
    paired_report = output.parent / (stem + '-paired.json.gz')
    return paired_report, output.parent / (stem + '-saved-check.json'), output.parent / (stem + '-checkpoints')


def expected_counts(counts):
    """Predeclare exact phase counts; missing or repeated work cannot pass."""
    drawings, scenes, diagnostics, rules = [counts[k] for k in ('drawings', 'scenes', 'diagnostics', 'rule_cases')]
    batches = (rules + owned.RESOURCES['rule_batch_size'] - 1) // owned.RESOURCES['rule_batch_size']
    return {'entry_binding': 1, 'archive_context': drawings,
            'production_old': 2 * scenes, 'production_owned': 2 * scenes,
            'diagnostic_old': 2 * diagnostics, 'diagnostic_owned': 2 * diagnostics,
            'paired_expected_hash': scenes + diagnostics, 'paired_compare_hash': 4 * (scenes + diagnostics),
            'rule_old': rules, 'rule_owned': rules, 'rule_compare_hash': rules,
            'online_drawing_verify': drawings, 'online_rule_verify': batches,
            'checkpoint_write': drawings + batches, 'checkpoint_reference_hash': drawings + batches,
            'summary': 1, 'final_binding': 1, 'paired_report_write': 1, 'saved_check': 1,
            'artifact_reference_hash': 2, 'post_check_binding': 1}


def phase_order(old):
    """Declare exact chronological labels independently of measured execution."""
    stages = ['entry_binding']
    for i, row in enumerate(old['records']):
        stages.append('archive_context')
        for j, scene in enumerate(row['scenes']):
            jobs = [('production', i + j)] + [('diagnostic', i + j + k)
                for k in range(row['diagnostic_counts'].get(scene['id'], 0))]
            for kind, parity in jobs:
                stages.append('paired_expected_hash')
                for repeat in range(2):
                    names = ['old', 'owned'] if (repeat + parity) % 2 == 0 else ['owned', 'old']
                    for name in names:
                        stages.extend([kind + '_' + name, 'paired_compare_hash'])
        stages.extend(['online_drawing_verify', 'checkpoint_write', 'checkpoint_reference_hash'])
    for offset in range(0, len(old['rules']), owned.RESOURCES['rule_batch_size']):
        for _ in old['rules'][offset:offset + owned.RESOURCES['rule_batch_size']]:
            stages.extend(['rule_old', 'rule_owned', 'rule_compare_hash'])
        stages.extend(['online_rule_verify', 'checkpoint_write', 'checkpoint_reference_hash'])
    stages.extend(['final_binding', 'summary', 'paired_report_write', 'saved_check',
                   'artifact_reference_hash', 'artifact_reference_hash', 'post_check_binding'])
    return stages


def verify_cost(receipt, manifest, paired_report):
    """Rebuild exclusive accounting and cross-check it against recorded calls."""
    ledger = verify_ledger(receipt['ledger'])
    counts = {k: v for k, v in expected_counts(manifest['counts']).items() if v}
    same({k: v['count'] for k, v in ledger['stages'].items()}, counts, 'phase coverage')
    same(digest([r['stage'] for r in ledger['records']]), manifest['phase_order_sha256'], 'measured phase order')
    require(all(v['failed'] == 0 for v in ledger['stages'].values()), 'failed measured phase')
    same(receipt['scope'], SCOPE, 'receipt scope')
    same(receipt['counts'], manifest['counts'], 'receipt population')
    same(receipt['source_sha256'], manifest['source_sha256'], 'receipt sources')
    same(receipt['input_sha256'], manifest['input_sha256'], 'receipt inputs')
    same(receipt['algorithm_calls'], {'production': 4 * manifest['counts']['scenes'],
        'diagnostic': 4 * manifest['counts']['diagnostics'], 'rule': 2 * manifest['counts']['rule_cases'],
        'oracle': 0}, 'algorithm call counts')
    for kind, key in (('production', 'production'), ('diagnostic', 'diagnostics')):
        for name, label in (('old', 'old'), ('new', 'owned')):
            inner = sum(r[name + '_seconds'] for r in paired_report['summary'][key]['paired_repetitions'])
            outer = ledger['stages'].get(kind + '_' + label, {'elapsed_ns': 0})['elapsed_ns'] / 1e9
            require(outer >= inner, 'call timers exceed containing phase')
    same([paired_report['execution']['resumed_drawings'], paired_report['execution']['resumed_rule_batches']],
         [0, 0], 'fresh-work requirement')
    main = receipt['main_interval']
    require(set(main) == {'start_ns', 'end_ns'}, 'main interval fields')
    require(all(type(main[k]) is int for k in main), 'main interval integer clock')
    require(0 <= main['start_ns'] <= main['end_ns'] <= ledger['wall_ns'], 'main interval bounds')
    records = ledger['records']
    require(records[0]['end_ns'] <= main['start_ns'] <= records[1]['start_ns'], 'main start boundary')
    # Exact declared order keeps all post-run verification outside this interval.
    summary_index = next(i for i, r in enumerate(records) if r['stage'] == 'summary')
    require(records[summary_index]['end_ns'] <= main['end_ns'] <= records[summary_index + 1]['start_ns'],
            'main end boundary')
    same(paired_report['execution']['wall_seconds'], (main['end_ns'] - main['start_ns']) / 1e9, 'main clock binding')
    # Nanosecond boundaries are observations, not independently remeasured clocks.
    return ledger


def execute(manifest_path, output):
    """Fresh, single-worker measurement with full old-format atomic evidence."""
    paired_path, saved_check, directory = output_paths(output)
    require(not any(p.exists() for p in (output, paired_path, saved_check, directory)),
            'fresh output paths required; use a new name after interruption')
    ledger = TimerLedger()
    mh = None
    refs, rule_refs, compacts, rule_summaries = [], [], [], []
    try:
        # An entry failure is still associated with the submitted manifest bytes.
        mh = checksum(manifest_path)
        manifest, old, mh, parent_mh = ledger.measure('entry_binding', bound_manifest, manifest_path)
        main_start = ledger.snapshot()['wall_ns']
        for number, row in enumerate(old['records']):
            result = run_drawing(ledger, old, row, number)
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
        receipt = {'schema_version': 1, 'version': VERSION, 'manifest_sha256': mh,
            'source_sha256': manifest['source_sha256'], 'input_sha256': manifest['input_sha256'],
            'counts': manifest['counts'], 'scope': SCOPE, 'outputs': outputs, 'ledger': clock,
            'main_interval': {'start_ns': main_start, 'end_ns': main_end},
            'algorithm_calls': {'production': 4 * manifest['counts']['scenes'],
                'diagnostic': 4 * manifest['counts']['diagnostics'], 'rule': 2 * manifest['counts']['rule_cases'], 'oracle': 0}}
        verify_cost(receipt, manifest, paired_report)
        write_atomic(output, receipt)
    except BaseException as error:
        # Preserve partial evidence and phase failures, never publish a success.
        owned.previous.record_failure(directory, mh, {'measurement': VERSION, 'ledger': ledger.snapshot()}, error)
        raise
    return {'wall_seconds': clock['wall_ns'] / 1e9, 'main_seconds': paired_report['execution']['wall_seconds'],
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
              'evidence_check': reference(evidence_path), 'exclusive_accounting_verified': True,
              'phase_counts_verified': True, 'full_evidence_rechecked': True,
              'wall_ns': ledger['wall_ns'], 'measured_ns': ledger['measured_ns'],
              'unassigned_ns': ledger['unassigned_ns'], 'algorithm_reruns': 0, 'oracle_searches': 0,
              'scope': 'Saved full outputs and recorded timing arithmetic; no clock remeasurement.'}
    write_atomic(output, result)
    return {k: v for k, v in result.items() if k != 'source_sha256'}


def main():
    """Keep declaration, fresh measurement and saved-only verification separate."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=('prepare', 'run', 'check'))
    parser.add_argument('--manifest', type=Path, required=True)
    parser.add_argument('--report', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.command == 'prepare':
        result = prepare(args.manifest)
    elif args.command == 'run':
        require(args.output is not None, 'run needs --output')
        result = execute(args.manifest, args.output)
    else:
        require(args.report is not None and args.output is not None, 'check needs --report and --output')
        result = check(args.manifest, args.report, args.output)
    print(json.dumps(result, ensure_ascii=False, indent=2), flush=True)


if __name__ == '__main__':
    main()
