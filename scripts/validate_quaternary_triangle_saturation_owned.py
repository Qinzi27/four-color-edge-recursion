"""Freeze an ownership-based closure copy change and compare complete outputs.

The prefilter implementation is the timed baseline. Only its outer saturation
closure owns fewer direct deepcopy calls; no mathematical inference changes.
Saved replay checks identity, declared coverage, copy arithmetic and recorded
timing fields. It never reruns a producer, propagator, detector or oracle.
"""

from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from datetime import datetime, timezone
from math import isfinite
from pathlib import Path
from statistics import median
from time import perf_counter
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts import validate_quaternary_triangle_saturation_prefilter as previous
from scripts import validate_quaternary_triangle_saturation_profile as profile
from scripts.quaternary_contact_model import NameState
from scripts.quaternary_triangle_saturation_owned_contacts import propagate_owned_contacts
from scripts.quaternary_triangle_saturation_owned_low_color import solve_owned_triangle_saturation

VERSION = 'quaternary-triangle-saturation-owned-experiment-v1'
PROTOCOL = 'docs/QUATERNARY_TRIANGLE_SATURATION_OWNED_PROTOCOL-2026-10-03.md'
ARCHIVES = {
    'prefilter': profile.ARCHIVES,
    'profile': tuple('outputs/quaternary-triangle-saturation-profile-' + suffix for suffix in (
        'manifest-2026-10-03.json.gz', '2026-10-03.json.gz', 'check-2026-10-03.json')),
}
INPUT_PATHS = tuple(name for names in ARCHIVES.values() for name in names)
NEW_SOURCES = (
    'scripts/quaternary_triangle_saturation_owned_contacts.py',
    'scripts/quaternary_triangle_saturation_owned_low_color.py',
    'tests/test_quaternary_triangle_saturation_owned_contacts.py',
    'tests/test_quaternary_triangle_saturation_owned_low_color.py',
    'scripts/validate_quaternary_triangle_saturation_owned.py',
    'tests/test_validate_quaternary_triangle_saturation_owned.py', PROTOCOL)
RESOURCES = {'workers': 1, 'paired_repetitions': 2, 'decision_limit': 128, 'probe_limit': 8192,
             'oracle_searches': 0, 'rule_batch_size': 128, 'rule_calls_per_version': 1,
             'warmup_calls': 0, 'work_log': False, 'profiling': False}
COPY_FIELDS = ('closure_calls', 'outer_rounds', 'old_direct_deepcopies',
               'new_direct_deepcopies', 'eliminated_direct_deepcopies')
TIMING_SCOPE = ('prefilter versus owned calls only; no profiling or work_log; '
                'rule regression comparisons untimed; copy counts derived outside timers')
same, require, digest = previous.same, previous.require, previous.digest
read_report, checksum = previous.read_report, previous.checksum
write_atomic, reference, bound_reference = previous.write_atomic, previous.reference, previous.bound_reference


def environment():
    """Record portable measurement metadata without local runtime paths."""
    result = profile.environment()
    result.pop('profile_timer')
    return result


def sources():
    """Preserve all 295 frozen sources and add only seven declared files."""
    old = profile.sources()
    same(old, read_report(ROOT / ARCHIVES['profile'][0])['source_sha256'], 'old 295 source chain')
    require(len(old) == 295, 'prior source count')
    result = {**old, **{name: checksum(ROOT / name) for name in NEW_SOURCES}}
    require(len(result) == 302, 'owned source count')
    return result


def archives():
    """Bind six completed direct inputs and the prefilter/profile ancestry."""
    out = {}
    manifests = {'prefilter': previous.bound_manifest(ROOT / ARCHIVES['prefilter'][0]),
                 'profile': profile.bound_manifest(ROOT / ARCHIVES['profile'][0])}
    flags = {'prefilter': ('passed', 'all_producer_outputs_exactly_equal',
                          'all_conditional_outputs_exactly_equal', 'all_rule_evidence_verified',
                          'all_actual_work_verified'),
             'profile': ('passed', 'all_full_outputs_equal', 'profile_arithmetic_verified')}
    for kind, names in ARCHIVES.items():
        manifest = manifests[kind]
        report, check = [read_report(ROOT / name) for name in names[1:]]
        mh = checksum(ROOT / names[0])
        same([report['manifest_sha256'], check['manifest_sha256']], [mh, mh], 'archive manifest binding')
        same(check['report_sha256'], checksum(ROOT / names[1]), 'archive report binding')
        same(check['source_sha256'], manifest['source_sha256'], 'archive source binding')
        require(all(check.get(flag) is True for flag in flags[kind]), 'incomplete archive ' + kind)
        same(len(report['checkpoints']), len(manifest['records']), 'archive checkpoint coverage')
        out[kind] = {'manifest': manifest, 'report': report, 'check': check, 'manifest_sha256': mh}
        if kind == 'profile':
            same(check['counts'], manifest['counts'], 'profile completed population')
    same(out['profile']['manifest']['input_sha256'],
         {name: checksum(ROOT / name) for name in ARCHIVES['prefilter']}, 'profile prefilter ancestry')
    return out


def rule_inputs():
    """Declare literal closure inputs from all 6,120 prior detector cases.

    Declared domains become explicit quaternary state premises and equalities
    remain explicit, including the empty list. This is a conditional regression
    corpus; it is not a census of reachable producer states or a new oracle test.
    No propagation or discovery is performed by this conversion.
    """
    inputs = []
    for case in previous.rule_cases():
        document = deepcopy(case['document'])
        require('anchors' not in document and 'states' not in document,
                'rule templates must not already contain anchors or states')
        same(len(document['sides']), len(case['domains']), 'rule side/domain alignment')
        document['states'] = {side: NameState.from_candidates(domain).to_quaternary()
                              for side, domain in zip(document['sides'], case['domains'])}
        document['equal_names'] = deepcopy(case['equal_names'])
        inputs.append({'id': case['id'], 'family': case['family'],
                       'source_case_sha256': digest(case), 'document': document,
                       'input_sha256': digest(document)})
    return inputs


def records_from(bundles):
    """Freeze both direct checkpoint origins around unchanged prefilter rows."""
    pref, prof = bundles['prefilter'], bundles['profile']
    rows, old_rows = pref['manifest']['records'], prof['manifest']['records']
    same(len(rows), len(old_rows), 'archive drawing correspondence')
    result = []
    for number, (row, old) in enumerate(zip(rows, old_rows)):
        for field in ('key', 'eligibility', 'geometry'):
            same(row[field], old[field], 'archive common field ' + field)
        same([s['id'] for s in row['scenes']], [s['id'] for s in old['scenes']], 'archive scenes')
        for first, second in zip(row['scenes'], old['scenes']):
            for field in ('raw_sha256', 'envelope_sha256'):
                same(first[field], second[field], 'archive scene identity')
        pref_ref = pref['report']['checkpoints'][number]
        same(old['prefilter_reference'], pref_ref, 'profile parent checkpoint')
        same(old['prefilter_record_sha256'], digest(row), 'profile parent record')
        result.append({**deepcopy(row), 'prefilter_reference': pref_ref,
                       'prefilter_record_sha256': digest(row),
                       'profile_reference': prof['report']['checkpoints'][number],
                       'profile_record_sha256': digest(old)})
    return result


def inventory(records, rules):
    """Count retained exclusions, scenarios and conditional declaration references."""
    return {'drawings': len(records), 'eligibility': dict(Counter(r['eligibility'] for r in records)),
            'scenes': sum(len(r['scenes']) for r in records),
            'diagnostics': sum(sum(r['diagnostic_counts'].values()) for r in records),
            'rule_cases': len(rules)}


def prepare(path):
    """Freeze complete rule inputs and archives before evaluating any case."""
    require(not path.exists(), 'manifest exists')
    before, inputs = sources(), {name: checksum(ROOT / name) for name in INPUT_PATHS}
    bundles = archives()
    records, rules = records_from(bundles), rule_inputs()
    counts = inventory(records, rules)
    same([counts['drawings'], counts['scenes'], counts['diagnostics'], counts['rule_cases']],
         [537, 975, 1846, 6120], 'declared coverage')
    same(before, sources(), 'source drift during prepare')
    same(inputs, {name: checksum(ROOT / name) for name in INPUT_PATHS}, 'input drift during prepare')
    manifest = {'schema_version': 1, 'version': VERSION, 'source_sha256': before,
                'input_sha256': inputs, 'resources': RESOURCES, 'environment': environment(),
                'records': records, 'rules': rules, 'rules_sha256': digest(rules), 'counts': counts,
                'archive_hashes': deepcopy(bundles['prefilter']['manifest']['archive_hashes']),
                'direct_archive_hashes': {k: value['manifest_sha256'] for k, value in bundles.items()},
                'histories': deepcopy(bundles['prefilter']['manifest']['histories']),
                'producer_or_propagator_runs_before_freeze': 0, 'oracle_searches_before_freeze': 0,
                'created_at_utc': datetime.now(timezone.utc).isoformat()}
    write_atomic(path, manifest)
    return counts


def bound_manifest(path):
    """Rebuild declarations and bind complete ancestry without running algorithms."""
    manifest = read_report(path)
    same([manifest['schema_version'], manifest['version']], [1, VERSION], 'manifest schema')
    same(manifest['source_sha256'], sources(), 'source drift')
    same(manifest['input_sha256'], {name: checksum(ROOT / name) for name in INPUT_PATHS}, 'input drift')
    same(manifest['resources'], RESOURCES, 'resource drift')
    same([manifest['producer_or_propagator_runs_before_freeze'], manifest['oracle_searches_before_freeze']],
         [0, 0], 'pre-freeze execution claim')
    bundles = archives()
    same(manifest['records'], records_from(bundles), 'record substitution')
    same(manifest['rules'], rule_inputs(), 'rule input substitution')
    same(manifest['rules_sha256'], digest(manifest['rules']), 'rule input freeze')
    same(manifest['counts'], inventory(manifest['records'], manifest['rules']), 'frozen inventory')
    same(manifest['archive_hashes'], bundles['prefilter']['manifest']['archive_hashes'], 'old ancestry')
    same(manifest['direct_archive_hashes'], {k: value['manifest_sha256'] for k, value in bundles.items()},
         'direct archive hashes')
    same(manifest['histories'], bundles['prefilter']['manifest']['histories'], 'history coverage')
    return manifest


def context(manifest, row, *, check_source_part=False):
    """Bind original, prefilter and profiled outputs before using any baseline."""
    original, diagnostics = previous.context(manifest, row, check_source_part=check_source_part)
    for kind in ('prefilter', 'profile'):
        saved = bound_reference(row[kind + '_reference'])
        same([saved['manifest_sha256'], saved['record_sha256']],
             [manifest['direct_archive_hashes'][kind], row[kind + '_record_sha256']], 'direct checkpoint binding')
        same(saved['result']['key'], row['key'], 'direct checkpoint key')
        same([r['scenario'] for r in saved['result']['runs']], [r['scenario'] for r in original],
             'direct checkpoint scenarios')
        for entry, run in zip(original, saved['result']['runs']):
            same(run['result'], entry['result'], 'direct baseline complete output')
    return original, diagnostics


def copy_counts(result, *, producer):
    """Derive outer-closure direct deepcopy counts, not recursive copy work.

    Both implementations make two initial copies and one final copy per closure.
    Each old round copies its document and base outcome; ownership removes only
    the base-outcome copy. Wrappers, diamond closure, recursion, bytes and timings
    are outside this counter. Integration unit tests count actual direct calls.
    """
    outcomes = [phase['outcome'] for phase in result['run']['phases']] if producer else [result]
    rounds = 0
    for outcome in outcomes:
        entries = outcome['triangle_saturation']['rounds']
        require(isinstance(entries, list) and bool(entries), 'missing closure rounds')
        rounds += len(entries)
    calls = len(outcomes)
    return {'closure_calls': calls, 'outer_rounds': rounds,
            'old_direct_deepcopies': 3 * calls + 2 * rounds,
            'new_direct_deepcopies': 3 * calls + rounds, 'eliminated_direct_deepcopies': rounds}


def run_drawing(manifest, row, number):
    """Time prefilter and owned implementations in two balanced paired passes."""
    original, diagnostics = context(manifest, row)
    runs = []
    for j, entry in enumerate(original):
        raw, geometry = entry['raw_document'], row['geometry']
        kwargs = {'geometry': geometry, 'decision_limit': RESOURCES['decision_limit'],
                  'probe_limit': RESOURCES['probe_limit']}
        result, timings = previous.paired(
            lambda: previous.solve_prefilter_triangle_saturation(raw, **kwargs),
            lambda: solve_owned_triangle_saturation(raw, **kwargs), entry['result'], number + j)
        item = {'scenario': entry['scenario'], 'result': result, 'timings': timings,
                'copy_counts': copy_counts(result, producer=True), 'diagnostics': []}
        for k, old in enumerate(diagnostics.get(entry['scenario'], [])):
            document = old['input']
            outcome, times = previous.paired(lambda: previous.propagate_prefilter_contacts(document),
                lambda: propagate_owned_contacts(document), old['outcome'], number + j + k)
            item['diagnostics'].append({'index': k, 'input_sha256': digest(document), 'outcome': outcome,
                'timings': times, 'copy_counts': copy_counts(outcome, producer=False)})
        runs.append(item)
    return {'key': row['key'], 'runs': runs}


def verify_drawing(manifest, row, saved, number):
    """Check saved full outputs, clocks and arithmetic without invoking producers."""
    original, diagnostics = context(manifest, row, check_source_part=True)
    same(sorted(saved), ['key', 'runs'], 'drawing fields')
    same(saved['key'], row['key'], 'drawing key')
    same([r['scenario'] for r in saved['runs']], [s['id'] for s in row['scenes']], 'scene coverage')
    for j, (entry, run) in enumerate(zip(original, saved['runs'])):
        same(sorted(run), sorted(('scenario', 'result', 'timings', 'copy_counts', 'diagnostics')), 'run fields')
        same(run['result'], entry['result'], 'full producer equality')
        previous.verify_timing(run['timings'], entry['result'], number + j)
        same(run['copy_counts'], copy_counts(run['result'], producer=True), 'producer copy count')
        old_conditions = diagnostics.get(entry['scenario'], [])
        same(len(run['diagnostics']), len(old_conditions), 'conditional coverage')
        for k, (old, new) in enumerate(zip(old_conditions, run['diagnostics'])):
            same(sorted(new), sorted(('index', 'input_sha256', 'outcome', 'timings', 'copy_counts')), 'conditional fields')
            same([new['index'], new['input_sha256']], [k, digest(old['input'])], 'conditional identity')
            same(new['outcome'], old['outcome'], 'full conditional equality')
            previous.verify_timing(new['timings'], old['outcome'], number + j + k)
            same(new['copy_counts'], copy_counts(new['outcome'], producer=False), 'conditional copies')


def rule_batch(cases):
    """Execute one old and one new closure per declared conditional regression.

    Save both full outcomes. The saved old value is an online baseline result,
    not an independently proved oracle answer or a new mathematical audit.
    """
    rows = []
    for case in cases:
        document = case['document']
        baseline = previous.propagate_prefilter_contacts(document)
        outcome = propagate_owned_contacts(document)
        previous.equal_output(outcome, baseline, {'rule_case': case['id']})
        rows.append({'id': case['id'], 'input_sha256': digest(document),
                     'source_case_sha256': case['source_case_sha256'], 'baseline': baseline,
                     'outcome': outcome, 'baseline_sha256': digest(baseline),
                     'outcome_sha256': digest(outcome), 'copy_counts': copy_counts(outcome, producer=False)})
    return rows


def verify_rules(cases, rows):
    """Verify stored rule identities and equality; never recompute propagation."""
    same(len(rows), len(cases), 'rule batch coverage')
    expected_fields = ('id', 'input_sha256', 'source_case_sha256', 'baseline', 'outcome',
                       'baseline_sha256', 'outcome_sha256', 'copy_counts')
    for case, row in zip(cases, rows):
        same(sorted(row), sorted(expected_fields), 'rule fields')
        same([row['id'], row['input_sha256'], row['source_case_sha256']],
             [case['id'], digest(case['document']), case['source_case_sha256']], 'rule identity')
        for field in ('baseline', 'outcome'):
            same(row[field]['original_input'], case['document'], 'rule literal premises')
            same(row[field + '_sha256'], digest(row[field]), 'rule saved output hash')
        same(row['outcome'], row['baseline'], 'saved full rule equivalence')
        same(row['copy_counts'], copy_counts(row['outcome'], producer=False), 'rule copy count')


def compact(saved):
    """Keep only per-input counters and timings after full evidence is saved."""
    result = {'production': [], 'diagnostics': []}
    for run in saved['runs']:
        for kind, items in (('production', [run]), ('diagnostics', run['diagnostics'])):
            for item in items:
                result[kind].append({'timings': item['timings'], 'copy_counts': item['copy_counts']})
    return result


def compact_rules(rows):
    """Drop rule trace bodies only from the in-memory summary accumulator."""
    return [{'copy_counts': row['copy_counts'], 'status': row['outcome']['status']} for row in rows]


def sum_copies(items):
    """Retain zero-valued keys for empty groups and literal integer accounting."""
    result = dict.fromkeys(COPY_FIELDS, 0)
    for item in items:
        for field in COPY_FIELDS:
            result[field] += item['copy_counts'][field]
    return result


def summary(compacts, rules):
    """Separate one-execution copy counts from two recorded timing repetitions."""
    result = {}
    for kind in ('production', 'diagnostics'):
        items = [item for row in compacts for item in row[kind]]
        repetitions = []
        for repeat in range(RESOURCES['paired_repetitions']):
            old = sum(item['timings'][repeat]['old_seconds'] for item in items)
            new = sum(item['timings'][repeat]['new_seconds'] for item in items)
            repetitions.append({'repeat': repeat, 'old_seconds': old, 'new_seconds': new,
                                'new_over_old': new / old if old else None})
        ratios = [median(t['new_seconds'] for t in item['timings']) /
                  median(t['old_seconds'] for t in item['timings']) for item in items
                  if median(t['old_seconds'] for t in item['timings']) > 0]
        result[kind] = {'items': len(items), 'copy_counts': sum_copies(items),
                        'paired_repetitions': repetitions,
                        'median_item_ratio': median(ratios) if ratios else None}
    result['rules'] = {'cases': len(rules), 'copy_counts': sum_copies(rules),
                       'status_counts': dict(Counter(row['status'] for row in rules))}
    return result


def execute(manifest_path, output):
    """Run one worker with atomic drawing/rule shards and verified resumption."""
    require(not output.exists(), 'report exists')
    manifest = bound_manifest(manifest_path)
    same(manifest['environment'], environment(), 'execution environment changed')
    mh, refs, rule_refs, compacts, rule_summaries = checksum(manifest_path), [], [], [], []
    directory = output.parent / (output.name.removesuffix('.json.gz') + '-checkpoints')
    resumed_drawings, resumed_rules = 0, 0
    start = perf_counter()
    for number, row in enumerate(manifest['records']):
        path = directory / f'{number:03d}-{row["key"][:12]}.json.gz'
        try:
            if path.exists():
                saved = read_report(path)
                same([saved['manifest_sha256'], saved['record_sha256']], [mh, digest(row)], 'drawing resume binding')
                verify_drawing(manifest, row, saved['result'], number)
                resumed_drawings += 1
            else:
                result = run_drawing(manifest, row, number)
                verify_drawing(manifest, row, result, number)
                saved = {'manifest_sha256': mh, 'record_sha256': digest(row), 'result': result}
                write_atomic(path, saved)
            refs.append(reference(path))
            compacts.append(compact(saved['result']))
        except Exception as error:
            previous.record_failure(directory, mh, {'drawing_index': number, 'record': row}, error)
            raise
        if (number + 1) % 25 == 0 or number + 1 == len(manifest['records']):
            print(json.dumps({'completed_drawings': number + 1, 'total': len(manifest['records'])}), flush=True)
    size = RESOURCES['rule_batch_size']
    for offset in range(0, len(manifest['rules']), size):
        batch = manifest['rules'][offset:offset + size]
        path = directory / f'rules-{offset:05d}.json.gz'
        try:
            if path.exists():
                saved = read_report(path)
                same([saved['manifest_sha256'], saved['input_sha256']], [mh, digest(batch)], 'rule resume binding')
                verify_rules(batch, saved['rows'])
                resumed_rules += 1
            else:
                rows = rule_batch(batch)
                verify_rules(batch, rows)
                saved = {'manifest_sha256': mh, 'input_sha256': digest(batch), 'rows': rows}
                write_atomic(path, saved)
            rule_refs.append(reference(path))
            rule_summaries.extend(compact_rules(saved['rows']))
        except Exception as error:
            previous.record_failure(directory, mh, {'rule_offset': offset, 'cases': batch}, error)
            raise
        print(json.dumps({'completed_rule_cases': offset + len(batch), 'total': len(manifest['rules'])}), flush=True)
    same(manifest['source_sha256'], sources(), 'source drift during execution')
    same(manifest['input_sha256'], {name: checksum(ROOT / name) for name in INPUT_PATHS}, 'input drift during execution')
    report = {'schema_version': 1, 'version': VERSION, 'manifest_sha256': mh,
              'checkpoints': refs, 'rule_checkpoints': rule_refs, 'summary': summary(compacts, rule_summaries),
              'execution': {'workers': 1, 'resumed_drawings': resumed_drawings,
                  'resumed_rule_batches': resumed_rules, 'wall_seconds': perf_counter() - start,
                  'environment': environment(), 'new_oracle_searches': 0,
                  'timing_scope': TIMING_SCOPE}}
    write_atomic(output, report)
    return report['summary']


def check(manifest_path, report_path, output):
    """Check all saved evidence and summaries without any producer reruns."""
    require(not output.exists(), 'check output exists')
    manifest, report = bound_manifest(manifest_path), read_report(report_path)
    mh = checksum(manifest_path)
    same([report['schema_version'], report['version'], report['manifest_sha256']], [1, VERSION, mh], 'report binding')
    same(len(report['checkpoints']), len(manifest['records']), 'drawing coverage')
    size = RESOURCES['rule_batch_size']
    batches = [manifest['rules'][offset:offset + size] for offset in range(0, len(manifest['rules']), size)]
    same(len(report['rule_checkpoints']), len(batches), 'rule batch coverage')
    refs = report['checkpoints'] + report['rule_checkpoints']
    same(len({ref['path'] for ref in refs}), len(refs), 'unique checkpoint references')
    execution = report['execution']
    same(sorted(execution), sorted(('workers', 'resumed_drawings', 'resumed_rule_batches', 'wall_seconds',
                                    'environment', 'new_oracle_searches', 'timing_scope')), 'execution fields')
    same([execution['workers'], execution['new_oracle_searches'], execution['environment']],
         [1, 0, manifest['environment']], 'execution conditions')
    same(execution['timing_scope'], TIMING_SCOPE, 'timing scope')
    for field, total in (('resumed_drawings', len(manifest['records'])), ('resumed_rule_batches', len(batches))):
        require(type(execution[field]) is int and 0 <= execution[field] <= total, 'resume count')
    seconds = execution['wall_seconds']
    require(type(seconds) in (int, float) and isfinite(seconds) and seconds >= 0, 'wall time')
    compacts, rules = [], []
    for number, (row, ref) in enumerate(zip(manifest['records'], report['checkpoints'])):
        saved = bound_reference(ref)
        same([saved['manifest_sha256'], saved['record_sha256']], [mh, digest(row)], 'drawing checkpoint binding')
        verify_drawing(manifest, row, saved['result'], number)
        compacts.append(compact(saved['result']))
        if (number + 1) % 50 == 0:
            print(json.dumps({'checked_drawings': number + 1}), flush=True)
    for batch, ref in zip(batches, report['rule_checkpoints']):
        saved = bound_reference(ref)
        same([saved['manifest_sha256'], saved['input_sha256']], [mh, digest(batch)], 'rule checkpoint binding')
        verify_rules(batch, saved['rows'])
        rules.extend(compact_rules(saved['rows']))
    counts = summary(compacts, rules)
    same(report['summary'], counts, 'summary reconstruction')
    same([counts['production']['items'], counts['diagnostics']['items'], counts['rules']['cases']],
         [manifest['counts']['scenes'], manifest['counts']['diagnostics'], manifest['counts']['rule_cases']], 'complete coverage')
    same(manifest['source_sha256'], sources(), 'source drift during check')
    same(manifest['input_sha256'], {name: checksum(ROOT / name) for name in INPUT_PATHS},
         'input drift during check')
    result = {'passed': True, 'manifest_sha256': mh, 'report_sha256': checksum(report_path),
              'source_sha256': manifest['source_sha256'], 'counts': manifest['counts'], 'summary': counts,
              'all_producer_outputs_exactly_equal': True, 'all_conditional_outputs_exactly_equal': True,
              'all_rule_regression_outputs_exactly_equal': True, 'outer_copy_arithmetic_verified': True,
              'producer_reruns': 0, 'propagation_reruns': 0, 'detector_reruns': 0, 'oracle_searches': 0,
              'scope': 'Saved complete output identity, declared rule regressions, copy-call arithmetic '
                       'and recorded timings only. No new mathematical audit or clock remeasurement.'}
    write_atomic(output, result)
    return {key: value for key, value in result.items() if key not in ('source_sha256', 'summary')}


def main():
    """Expose separate input freezing, paired execution and saved-only checks."""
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
    print(json.dumps(result, indent=2, ensure_ascii=False), flush=True)


if __name__ == '__main__':
    main()
