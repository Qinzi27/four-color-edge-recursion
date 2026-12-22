"""Benchmark complete JSON comparison on frozen saved outputs, never solvers.

A historical owned result is the expectation; the later workflow-cost result
is the independently parsed actual. Reusing that actual four times models one
paired verification group. It does not replay four historical algorithm returns.
All input reading and saved-result checking stay outside group call timers.
"""

from argparse import ArgumentParser
from copy import deepcopy
from datetime import datetime, timezone
from pathlib import Path
from statistics import median
from time import perf_counter_ns
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts import validate_quaternary_workflow_cost as cost
from scripts.quaternary_canonical_compare import FrozenJSONExpectation

owned = cost.owned
same, require, digest = owned.same, owned.require, owned.digest
read_report, checksum = owned.read_report, owned.checksum
write_atomic, reference, bound_reference = owned.write_atomic, owned.reference, owned.bound_reference
VERSION = 'quaternary-canonical-compare-experiment-v1'
PROTOCOL = 'docs/QUATERNARY_CANONICAL_COMPARE_PROTOCOL-2026-10-04.md'
COST_PATHS = tuple('outputs/quaternary-workflow-cost-' + suffix for suffix in (
    'manifest-2026-10-04.json.gz', '2026-10-04.json.gz', 'check-2026-10-04.json',
    'independent-review-2026-10-04.json'))
INPUT_PATHS = COST_PATHS + cost.PARENT_PATHS
NEW_SOURCES = ('scripts/quaternary_canonical_compare.py', 'tests/test_quaternary_canonical_compare.py',
               'scripts/validate_quaternary_canonical_compare.py',
               'tests/test_validate_quaternary_canonical_compare.py', PROTOCOL)
RESOURCES = {'workers': 1, 'repetitions': 2, 'comparisons_per_group': 4, 'rule_comparisons': 1,
             'rule_batch_size': 128, 'warmup_calls': 0, 'algorithm_runs': 0, 'oracle_searches': 0}
SCOPE = ('Local complete-comparison groups over independently parsed saved owned and workflow-cost outputs; '
         'same actual object reused four times per group; expectation construction, encoding, comparison, '
         'actual hashing and group cleanup included; input reading, parsing, binding and saved checks excluded. '
         'Rule semantic regression untimed. No coloring, propagation, detector or oracle runs, no historical '
         'four-return replay, no claim of whole-workflow speedup.')


def sources():
    """Add five new files while preserving all 307 workflow-cost source bytes."""
    old = cost.sources()
    same(old, read_report(ROOT / COST_PATHS[0])['source_sha256'], '307 source ancestry')
    result = {**old, **{name: checksum(ROOT / name) for name in NEW_SOURCES}}
    require(len(result) == 312, 'canonical source count')
    return result


def input_hashes():
    """Bind seven completed direct receipts; full shard references bind below."""
    return {name: checksum(ROOT / name) for name in INPUT_PATHS}


def archives():
    """Require both completed result families and verify every referenced byte hash."""
    cm, parent, cmh, pmh = cost.bound_manifest(ROOT / COST_PATHS[0])
    receipt, checked, independent = [read_report(ROOT / name) for name in COST_PATHS[1:]]
    same([receipt['manifest_sha256'], checked['manifest_sha256'], independent['manifest_sha256']],
         [cmh] * 3, 'cost manifest bindings')
    rh = checksum(ROOT / COST_PATHS[1])
    same([checked['report_sha256'], independent['report_sha256']], [rh, rh], 'cost report bindings')
    same(independent['check_sha256'], checksum(ROOT / COST_PATHS[2]), 'independent check binding')
    for report in (checked, independent):
        require(report['passed'] is True, 'prior check incomplete')
    require(all(checked[k] is True for k in ('exclusive_accounting_verified', 'phase_counts_verified',
                                           'full_evidence_rechecked')), 'cost check claims')
    require(independent['all_585_new_shards_compared_to_previous_owned_full_outputs'] is True,
            'prior independent complete-output comparison')
    same(checked['source_sha256'], cm['source_sha256'], 'cost checked source binding')
    paired = bound_reference(receipt['outputs']['paired_report'])
    saved = bound_reference(receipt['outputs']['saved_check'])
    extra = bound_reference(checked['evidence_check'])
    for report in (saved, extra):
        same([report['manifest_sha256'], report['report_sha256']],
             [pmh, receipt['outputs']['paired_report']['sha256']], 'saved evidence binding')
        require(report['passed'] is True, 'saved evidence check failed')
    cost.verify_cost(receipt, cm, paired)
    prior = read_report(ROOT / cost.PARENT_PATHS[1])
    same([paired['manifest_sha256'], prior['manifest_sha256']], [pmh, pmh], 'paired parent')
    refs = {}
    for report in (prior, paired):
        same(len(report['checkpoints']), len(parent['records']), 'drawing reference coverage')
        size = RESOURCES['rule_batch_size']
        same(len(report['rule_checkpoints']), (len(parent['rules']) + size - 1) // size, 'rule reference coverage')
        all_refs = report['checkpoints'] + report['rule_checkpoints']
        same(len({ref['path'] for ref in all_refs}), len(all_refs), 'unique family references')
        for ref in all_refs:
            if ref['path'] in refs:
                same(ref['sha256'], refs[ref['path']], 'repeated archive reference')
            refs[ref['path']] = ref['sha256']
    for name, expected in refs.items():
        same(checksum(ROOT / name), expected, 'upstream shard byte binding')
    return {'parent': parent, 'parent_sha256': pmh, 'prior': prior, 'actual': paired,
            'shard_sha256': refs}


def records_from(bundle):
    """Freeze ordered identities and original full-body references, not new graphs."""
    rows = []
    for i, row in enumerate(bundle['parent']['records']):
        rows.append({'key': row['key'], 'eligibility': row['eligibility'],
                     'parent_record_sha256': digest(row), 'scenes': deepcopy(row['scenes']),
                     'diagnostic_counts': deepcopy(row['diagnostic_counts']),
                     'expected_reference': bundle['prior']['checkpoints'][i],
                     'actual_reference': bundle['actual']['checkpoints'][i]})
    rules = []
    size = RESOURCES['rule_batch_size']
    for i, offset in enumerate(range(0, len(bundle['parent']['rules']), size)):
        batch = bundle['parent']['rules'][offset:offset + size]
        rules.append({'offset': offset, 'cases_sha256': digest(batch),
                      'cases': [{'id': c['id'], 'input_sha256': c['input_sha256'],
                                 'source_case_sha256': c['source_case_sha256']} for c in batch],
                      'expected_reference': bundle['prior']['rule_checkpoints'][i],
                      'actual_reference': bundle['actual']['rule_checkpoints'][i]})
    return rows, rules


def prepare(path):
    """Declare sources, inputs, ordered cases and repetitions before benchmarking."""
    require(not path.exists(), 'manifest exists')
    before, inputs = sources(), input_hashes()
    bundle = archives()
    records, rules = records_from(bundle)
    manifest = {'schema_version': 1, 'version': VERSION, 'source_sha256': before,
                'input_sha256': inputs, 'parent_manifest_sha256': bundle['parent_sha256'],
                'records': records, 'rules': rules, 'upstream_shard_sha256': bundle['shard_sha256'],
                'counts': bundle['parent']['counts'], 'resources': RESOURCES, 'scope': SCOPE,
                'environment': owned.environment(), 'formal_groups_before_freeze': 0,
                'algorithm_runs': 0, 'oracle_searches': 0, 'created_at_utc': datetime.now(timezone.utc).isoformat()}
    same(before, sources(), 'source drift during prepare')
    same(inputs, input_hashes(), 'input drift during prepare')
    write_atomic(path, manifest)
    return manifest['counts']


def bound_manifest(path):
    """Rebuild saved-input declarations, without comparing or generating new outputs."""
    manifest = read_report(path)
    same([manifest['schema_version'], manifest['version']], [1, VERSION], 'manifest schema')
    same(manifest['source_sha256'], sources(), 'source drift')
    same(manifest['input_sha256'], input_hashes(), 'input drift')
    same([manifest['resources'], manifest['scope']], [RESOURCES, SCOPE], 'experiment contract')
    same([manifest['formal_groups_before_freeze'], manifest['algorithm_runs'], manifest['oracle_searches']],
         [0, 0, 0], 'pre-freeze activity')
    bundle = archives()
    records, rules = records_from(bundle)
    same([manifest['records'], manifest['rules']], [records, rules], 'ordered input census')
    same(manifest['upstream_shard_sha256'], bundle['shard_sha256'], 'complete shard inventory')
    same([manifest['parent_manifest_sha256'], manifest['counts']],
         [bundle['parent_sha256'], bundle['parent']['counts']], 'parent declaration')
    same(manifest['environment'], owned.environment(), 'execution environment')
    return manifest


def load_drawing(manifest, row):
    """Bind expected and actual complete result bodies before any timed comparison."""
    bodies = [bound_reference(row[k]) for k in ('expected_reference', 'actual_reference')]
    for saved in bodies:
        same([saved['manifest_sha256'], saved['record_sha256']],
             [manifest['parent_manifest_sha256'], row['parent_record_sha256']], 'drawing binding')
        same(saved['result']['key'], row['key'], 'drawing key')
        same([r['scenario'] for r in saved['result']['runs']], [s['id'] for s in row['scenes']], 'scenario order')
    pairs = []
    for j, (expected, actual) in enumerate(zip(*(b['result']['runs'] for b in bodies))):
        identity = {'kind': 'production', 'scenario': expected['scenario'], 'index': None,
                    'input_sha256': row['scenes'][j]['raw_sha256']}
        pairs.append((identity, expected['result'], actual['result'], j,
                      expected['timings'][0]['old_sha256']))
        count = row['diagnostic_counts'].get(expected['scenario'], 0)
        same([len(expected['diagnostics']), len(actual['diagnostics'])], [count, count], 'diagnostic coverage')
        for k, (left, right) in enumerate(zip(expected['diagnostics'], actual['diagnostics'])):
            same([left['index'], right['index']], [k, k], 'diagnostic index')
            same(left['input_sha256'], right['input_sha256'], 'diagnostic input correspondence')
            identity = {'kind': 'diagnostic', 'scenario': expected['scenario'], 'index': k,
                        'input_sha256': left['input_sha256']}
            pairs.append((identity, left['outcome'], right['outcome'], j + k,
                          left['timings'][0]['old_sha256']))
    return pairs


def legacy_group(expected, actual, context, copies=4):
    """Reproduce the old expected hash and each full compare/hash operation."""
    expected_hash = digest(expected)
    return [cost.compare_hash(actual, expected, expected_hash, context) for _ in range(copies)]


def canonical_group(expected, actual, context, copies=4):
    """Include expectation construction and actual hashing inside the group."""
    snapshot = FrozenJSONExpectation(expected)
    return [snapshot.compare(actual, context) for _ in range(copies)]


def paired(expected, actual, identity, parity, fingerprint):
    """Measure whole comparison groups sequentially in balanced AB/BA order."""
    timings = []
    for repeat in range(RESOURCES['repetitions']):
        order = ['legacy', 'canonical'] if (repeat + parity) % 2 == 0 else ['canonical', 'legacy']
        record = {'repeat': repeat, 'order': order}
        for name in order:
            function = legacy_group if name == 'legacy' else canonical_group
            # Only tiny preceding hash lists are released outside the next clock.
            returned = None
            start = perf_counter_ns()
            returned = function(expected, actual, identity)
            record[name + '_ns'] = perf_counter_ns() - start
            same(returned, [fingerprint] * RESOURCES['comparisons_per_group'], 'group output hashes')
            record[name + '_hashes'] = returned
        timings.append(record)
    return timings


def run_drawing(manifest, row, number):
    """Compare every full production/conditional saved result, never recolor."""
    rows = []
    for identity, expected, actual, offset, fingerprint in load_drawing(manifest, row):
        times = paired(expected, actual, {'drawing_key': row['key'], **identity}, number + offset, fingerprint)
        rows.append({**identity, 'output_sha256': fingerprint, 'timings': times})
    return {'key': row['key'], 'rows': rows}


def verify_timing(rows, fingerprint, parity):
    """Validate literal nanosecond fields, order and all four returned hashes."""
    same(len(rows), RESOURCES['repetitions'], 'two repetitions')
    fields = ('repeat', 'order', 'legacy_ns', 'canonical_ns', 'legacy_hashes', 'canonical_hashes')
    for repeat, row in enumerate(rows):
        same(sorted(row), sorted(fields), 'timing fields')
        same([row['repeat'], row['order']], [repeat, ['legacy', 'canonical'] if (repeat + parity) % 2 == 0
                                           else ['canonical', 'legacy']], 'timing order')
        for name in ('legacy', 'canonical'):
            require(type(row[name + '_ns']) is int and row[name + '_ns'] >= 0, 'nonnegative integer duration')
            same(row[name + '_hashes'], [fingerprint] * RESOURCES['comparisons_per_group'], 'saved returned hashes')


def verify_drawing(manifest, row, saved, number):
    """Check full saved input equality with the old strict comparator, not the new code."""
    pairs = load_drawing(manifest, row)
    same(sorted(saved), ['key', 'rows'], 'drawing fields')
    same(saved['key'], row['key'], 'drawing identity')
    same(len(saved['rows']), len(pairs), 'complete pair coverage')
    for record, (identity, expected, actual, offset, fingerprint) in zip(saved['rows'], pairs):
        same(sorted(record), sorted((*identity, 'output_sha256', 'timings')), 'comparison fields')
        same({k: record[k] for k in identity}, identity, 'comparison identity')
        same(actual, expected, 'saved full expected/actual equality')
        same([digest(expected), digest(actual), record['output_sha256']], [fingerprint] * 3, 'full saved hashes')
        verify_timing(record['timings'], fingerprint, number + offset)


def load_rules(manifest, batch):
    """Align complete literal rule records across both previous saved runs."""
    left, right = [bound_reference(batch[k]) for k in ('expected_reference', 'actual_reference')]
    for body in (left, right):
        same([body['manifest_sha256'], body['input_sha256']],
             [manifest['parent_manifest_sha256'], batch['cases_sha256']], 'rule batch binding')
        same(len(body['rows']), len(batch['cases']), 'rule row coverage')
    same(left, right, 'complete prior rule shard correspondence')
    pairs = []
    for case, old, new in zip(batch['cases'], left['rows'], right['rows']):
        same({k: old[k] for k in case}, case, 'rule declaration identity')
        same([old['baseline']['original_input'], new['outcome']['original_input']],
             [old['outcome']['original_input']] * 2, 'rule literal input correspondence')
        same(digest(old['baseline']['original_input']), case['input_sha256'], 'rule input hash')
        pairs.append((case, old['baseline'], new['outcome'], old['outcome_sha256']))
    return pairs


def run_rules(manifest, batch):
    """Run one untimed legacy/new comparison of each declared saved rule case."""
    rows = []
    for case, expected, actual, fingerprint in load_rules(manifest, batch):
        before = legacy_group(expected, actual, case, copies=1)
        after = canonical_group(expected, actual, case, copies=1)
        same([before, after], [[fingerprint], [fingerprint]], 'rule comparator agreement')
        rows.append({**case, 'output_sha256': fingerprint, 'legacy_hashes': before, 'canonical_hashes': after})
    return rows


def verify_rules(manifest, batch, rows):
    """Re-read complete rule inputs and outcomes without rerunning either group."""
    pairs = load_rules(manifest, batch)
    same(len(rows), len(pairs), 'saved rule coverage')
    for row, (case, expected, actual, fingerprint) in zip(rows, pairs):
        same(sorted(row), sorted((*case, 'output_sha256', 'legacy_hashes', 'canonical_hashes')), 'rule fields')
        same({k: row[k] for k in case}, case, 'saved rule identity')
        same(expected, actual, 'full rule equivalence')
        same([digest(expected), digest(actual), row['output_sha256']], [fingerprint] * 3, 'rule full hashes')
        same([row['legacy_hashes'], row['canonical_hashes']], [[fingerprint]] * 2, 'rule saved comparator results')


def summarize(drawings, rules):
    """Report totals and item medians without conflating local and workflow costs."""
    result = {}
    for kind in ('production', 'diagnostic'):
        items = [r for drawing in drawings for r in drawing['rows'] if r['kind'] == kind]
        repeats = []
        for repeat in range(RESOURCES['repetitions']):
            old = sum(r['timings'][repeat]['legacy_ns'] for r in items)
            new = sum(r['timings'][repeat]['canonical_ns'] for r in items)
            repeats.append({'repeat': repeat, 'legacy_ns': old, 'canonical_ns': new,
                            'canonical_over_legacy': new / old if old else None})
        ratios = [median(t['canonical_ns'] for t in r['timings']) / median(t['legacy_ns'] for t in r['timings'])
                  for r in items if median(t['legacy_ns'] for t in r['timings']) > 0]
        result[kind] = {'items': len(items), 'repetitions': repeats,
                        'median_item_ratio': median(ratios) if ratios else None}
    n = result['production']['items'] + result['diagnostic']['items']
    result['work'] = {'timed_items': n, 'groups_per_version': 2 * n, 'timed_groups': 4 * n,
        'timed_actual_comparisons_per_version': 8 * n, 'timed_actual_comparisons': 16 * n,
        'large_serializations_legacy': 26 * n, 'large_serializations_canonical': 10 * n,
        'untimed_rule_cases': len(rules), 'untimed_rule_comparisons': 2 * len(rules),
        'algorithm_runs': 0, 'oracle_searches': 0}
    return result


def drift(manifest):
    """Retain byte integrity across each completed execution or saved check."""
    same(manifest['source_sha256'], sources(), 'source drift during work')
    same(manifest['input_sha256'], input_hashes(), 'input drift during work')
    for name, fingerprint in manifest['upstream_shard_sha256'].items():
        same(checksum(ROOT / name), fingerprint, 'upstream shard drift during work')


def execute(manifest_path, output):
    """Use unique fresh metadata shards; retain original full bodies by bound reference."""
    directory = output.parent / (output.name.removesuffix('.json.gz') + '-checkpoints')
    require(not output.exists() and not directory.exists(), 'fresh output paths required')
    manifest = bound_manifest(manifest_path)
    mh, drawings, rules, refs, rule_refs = checksum(manifest_path), [], [], [], []
    start = perf_counter_ns()
    failure_context = {'phase': 'before_loop'}
    try:
        for i, row in enumerate(manifest['records']):
            failure_context = {'phase': 'drawing', 'drawing_index': i, 'record': row}
            result = run_drawing(manifest, row, i)
            verify_drawing(manifest, row, result, i)
            path = directory / f'{i:03d}-{row["key"][:12]}.json.gz'
            write_atomic(path, {'manifest_sha256': mh, 'record_sha256': digest(row), 'result': result})
            refs.append(reference(path))
            drawings.append(result)
            if (i + 1) % 50 == 0 or i + 1 == len(manifest['records']):
                print(json.dumps({'compared_drawings': i + 1, 'total': len(manifest['records'])}), flush=True)
        for batch in manifest['rules']:
            failure_context = {'phase': 'rule', 'batch': batch}
            result = run_rules(manifest, batch)
            verify_rules(manifest, batch, result)
            path = directory / f'rules-{batch["offset"]:05d}.json.gz'
            write_atomic(path, {'manifest_sha256': mh, 'record_sha256': digest(batch), 'rows': result})
            rule_refs.append(reference(path))
            rules.extend(result)
        failure_context = {'phase': 'finalization'}
        drift(manifest)
        summary = summarize(drawings, rules)
        report = {'schema_version': 1, 'version': VERSION, 'manifest_sha256': mh, 'checkpoints': refs,
                  'rule_checkpoints': rule_refs, 'summary': summary, 'scope': SCOPE,
                  'execution': {'workers': 1, 'resumed': 0, 'environment': owned.environment(),
                                'main_wall_ns': perf_counter_ns() - start, 'algorithm_runs': 0, 'oracle_searches': 0}}
        write_atomic(output, report)
    except BaseException as error:
        owned.previous.record_failure(directory, mh, {'experiment': VERSION, **failure_context}, error)
        raise
    return summary


def check(manifest_path, report_path, output):
    """Independently reconstruct coverage, full equality and saved group arithmetic."""
    require(not output.exists(), 'check output exists')
    manifest, report = bound_manifest(manifest_path), read_report(report_path)
    mh = checksum(manifest_path)
    same([report['schema_version'], report['version'], report['manifest_sha256']], [1, VERSION, mh], 'report binding')
    same(report['scope'], SCOPE, 'timing scope')
    execution = report['execution']
    same(sorted(execution), sorted(('workers', 'resumed', 'environment', 'main_wall_ns', 'algorithm_runs', 'oracle_searches')),
         'execution fields')
    same([execution[k] for k in ('workers', 'resumed', 'environment', 'algorithm_runs', 'oracle_searches')],
         [1, 0, manifest['environment'], 0, 0], 'execution conditions')
    require(type(execution['main_wall_ns']) is int and execution['main_wall_ns'] >= 0, 'main duration')
    same([len(report['checkpoints']), len(report['rule_checkpoints'])],
         [len(manifest['records']), len(manifest['rules'])], 'checkpoint coverage')
    all_refs = report['checkpoints'] + report['rule_checkpoints']
    same(len({r['path'] for r in all_refs}), len(all_refs), 'unique checkpoint references')
    drawings, rules = [], []
    for i, (row, ref) in enumerate(zip(manifest['records'], report['checkpoints'])):
        saved = bound_reference(ref)
        same([saved['manifest_sha256'], saved['record_sha256']], [mh, digest(row)], 'drawing record binding')
        verify_drawing(manifest, row, saved['result'], i)
        drawings.append(saved['result'])
        if (i + 1) % 100 == 0:
            print(json.dumps({'checked_drawings': i + 1}), flush=True)
    for batch, ref in zip(manifest['rules'], report['rule_checkpoints']):
        saved = bound_reference(ref)
        same([saved['manifest_sha256'], saved['record_sha256']], [mh, digest(batch)], 'rule record binding')
        verify_rules(manifest, batch, saved['rows'])
        rules.extend(saved['rows'])
    summary = summarize(drawings, rules)
    same(summary, report['summary'], 'reconstructed local cost summary')
    same([summary['production']['items'], summary['diagnostic']['items'], len(rules)],
         [manifest['counts']['scenes'], manifest['counts']['diagnostics'], manifest['counts']['rule_cases']], 'input coverage')
    measured = sum(r[name + '_ns'] for kind in ('production', 'diagnostic')
                   for r in summary[kind]['repetitions'] for name in ('legacy', 'canonical'))
    require(measured <= execution['main_wall_ns'], 'group clocks exceed main wall')
    drift(manifest)
    result = {'passed': True, 'manifest_sha256': mh, 'report_sha256': checksum(report_path),
              'source_sha256': manifest['source_sha256'], 'counts': manifest['counts'], 'summary': summary,
              'all_complete_saved_outputs_equal': True, 'all_hashes_preserved': True,
              'coverage_and_recorded_timings_verified': True, 'timed_group_reruns': 0,
              'new_comparator_reruns': 0, 'algorithm_runs': 0, 'oracle_searches': 0,
              'scope': 'Old strict JSON comparison of full saved bodies, hash and timing arithmetic; '
                       'no benchmark replay, new comparator execution or historical clock remeasurement.'}
    write_atomic(output, result)
    return {k: v for k, v in result.items() if k not in ('source_sha256', 'summary')}


def main():
    """Separate declaration, local comparison timing and saved-only verification."""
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
