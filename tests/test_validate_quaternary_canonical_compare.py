"""Synthetic saved-JSON pipeline tests; no formal corpus or solver is used.

Only ancestry declarations are stubbed. The runner still reads separately
written gzip bodies, checks real byte hashes, publishes exclusively, rebuilds
record declarations, and performs its real saved-result checks.
"""

from contextlib import ExitStack, contextmanager, redirect_stdout
from copy import deepcopy
from io import StringIO
from itertools import count
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import validate_quaternary_canonical_compare as runner
from scripts import validate_quaternary_triangle_saturation_support as support
from scripts.quaternary_canonical_compare import FrozenJSONExpectation
from scripts.validate_quaternary_triangle_saturation_prefilter import EquivalenceMismatch


@contextmanager
def fixture():
    """Build one scene, two conditionals and one rule with independently read bodies."""
    with TemporaryDirectory() as directory, ExitStack() as stack:
        root = Path(directory)
        stack.enter_context(patch.object(runner, 'ROOT', root))
        stack.enter_context(patch.object(support, 'ROOT', root))
        stack.enter_context(redirect_stdout(StringIO()))
        raw = {'contacts': [['A', 'B']], 'states': {'A': '1000', 'B': '0111'}}
        output = {'original_input': raw, 'phases': [{'domain': [1, 2], 'eq': [],
                  'trace': {'name': '四😀', 'valid': True, 'weight': 1.0}}], 'result': {'A': 1, 'B': 2}}
        rules = [{'id': 'synthetic-rule', 'source_case_sha256': runner.digest({'rule': 1}),
                  'input_sha256': runner.digest(raw), 'document': raw}]
        row = {'key': 'synthetic-drawing', 'eligibility': 'ready',
               'scenes': [{'id': 'scene', 'raw_sha256': runner.digest(raw)}],
               'diagnostic_counts': {'scene': 2}}
        parent = {'records': [row], 'rules': rules,
                  'counts': {'drawings': 1, 'scenes': 1, 'diagnostics': 2, 'rule_cases': 1}}
        parent_hash = runner.digest(parent)
        diagnostics = []
        for i in range(2):
            conditional = deepcopy(output)
            conditional['conditional'] = {'index': i, 'candidate': i + 2}
            diagnostics.append({'index': i, 'input_sha256': runner.digest({'condition': i}),
                'outcome': conditional, 'timings': [{'old_sha256': runner.digest(conditional)}]})
        drawing = {'manifest_sha256': parent_hash, 'record_sha256': runner.digest(row),
            'result': {'key': row['key'], 'runs': [{'scenario': 'scene', 'result': output,
                'timings': [{'old_sha256': runner.digest(output)}], 'diagnostics': diagnostics}]}}
        case = {k: rules[0][k] for k in ('id', 'input_sha256', 'source_case_sha256')}
        rule_body = {'manifest_sha256': parent_hash, 'input_sha256': runner.digest(rules),
            'rows': [{**case, 'baseline': deepcopy(output), 'outcome': deepcopy(output),
                      'outcome_sha256': runner.digest(output)}]}
        serial = count()

        def publish(body, label='fixture'):
            """Publish a new gzip file and return its real portable byte reference."""
            path = root / 'outputs' / f'{label}-{next(serial)}.json.gz'
            runner.write_atomic(path, body)
            return runner.reference(path)

        bundle = {'parent': parent, 'parent_sha256': parent_hash,
            'prior': {'checkpoints': [publish(drawing, 'old-drawing')],
                      'rule_checkpoints': [publish(rule_body, 'old-rule')]},
            'actual': {'checkpoints': [publish(drawing, 'actual-drawing')],
                       'rule_checkpoints': [publish(rule_body, 'actual-rule')]}}
        refs = [ref for family in ('prior', 'actual') for kind in ('checkpoints', 'rule_checkpoints')
                for ref in bundle[family][kind]]
        bundle['shard_sha256'] = {ref['path']: ref['sha256'] for ref in refs}
        (root / 'synthetic-source.py').write_text('# frozen synthetic source\n', encoding='utf-8')
        runner.write_atomic(root / 'synthetic-parent.json', parent)
        stack.enter_context(patch.object(runner, 'sources', side_effect=lambda: {
            'synthetic-source.py': runner.checksum(root / 'synthetic-source.py')}))
        stack.enter_context(patch.object(runner, 'input_hashes', side_effect=lambda: {
            'synthetic-parent.json': runner.checksum(root / 'synthetic-parent.json')}))
        stack.enter_context(patch.object(runner, 'archives', return_value=bundle))
        manifest_path = root / 'outputs' / 'manifest.json.gz'
        runner.prepare(manifest_path)
        yield {'root': root, 'bundle': bundle, 'publish': publish, 'manifest_path': manifest_path,
               'manifest': runner.bound_manifest(manifest_path),
               'report_path': root / 'outputs' / 'comparison.json.gz',
               'check_path': root / 'outputs' / 'check.json', 'output': output}


def forbid_algorithms():
    """Guard every imported frozen producer/closure/detector entry point."""
    stack = ExitStack()
    owned = runner.owned
    for module, name in ((owned, 'solve_owned_triangle_saturation'),
                         (owned, 'propagate_owned_contacts'),
                         (owned.previous, 'solve_prefilter_triangle_saturation'),
                         (owned.previous, 'propagate_prefilter_contacts'),
                         (owned.previous, 'solve_triangle_saturation'),
                         (owned.previous, 'propagate_saturation_contacts'),
                         (owned.previous, 'find_triangle_saturations_prefilter')):
        stack.enter_context(patch.object(module, name, side_effect=AssertionError('algorithm rerun')))
    return stack


def changed_reference(fx, row, field, change):
    """Make a fresh altered source body, retaining normal envelope/hash binding."""
    altered = deepcopy(row)
    body = runner.bound_reference(altered[field])
    change(body)
    altered[field] = fx['publish'](body, 'altered-source')
    return altered


class CanonicalRunnerTests(unittest.TestCase):
    """Check declarations, timing semantics, saved evidence and failure retention."""

    def test_groups_match_hashes_and_preserve_complete_mismatch_evidence(self):
        expected = {'phase': [{'valid': True, 'name': '四😀', 'domain': [1, 2]}]}
        fingerprint = runner.digest(expected)
        for function in (runner.legacy_group, runner.canonical_group):
            self.assertEqual(function(expected, deepcopy(expected), 'fixture'), [fingerprint] * 4)
            actual = deepcopy(expected)
            actual['phase'][0]['domain'].append(3)
            with self.assertRaises(EquivalenceMismatch) as caught:
                function(expected, actual, {'scene': 1})
            self.assertEqual(caught.exception.evidence,
                {'expected': expected, 'actual': actual, 'context': {'scene': 1}})

    def test_two_repetition_ab_ba_groups_make_four_comparisons_each(self):
        value = {'nested': [1, False, '四']}
        fingerprint = runner.digest(value)
        for parity in (0, 1):
            snapshots = []
            def tracked_snapshot(expected):
                """Track real new comparisons without replacing their logic."""
                snapshot = FrozenJSONExpectation(expected)
                proxy = unittest.mock.Mock(wraps=snapshot)
                snapshots.append(proxy)
                return proxy
            with self.subTest(parity=parity), patch.object(runner, 'FrozenJSONExpectation', side_effect=tracked_snapshot), \
                    patch.object(runner.cost, 'compare_hash', wraps=runner.cost.compare_hash) as old_compare, \
                    patch.object(runner, 'perf_counter_ns', side_effect=count(100, 10)):
                timings = runner.paired(value, deepcopy(value), 'fixture', parity, fingerprint)
            runner.verify_timing(timings, fingerprint, parity)
            self.assertEqual(old_compare.call_count, 8)
            self.assertEqual([s.compare.call_count for s in snapshots], [4, 4])
            self.assertEqual([t['legacy_ns'] for t in timings], [10, 10])
            self.assertEqual(timings[0]['order'], ['legacy', 'canonical'] if parity == 0 else ['canonical', 'legacy'])
            self.assertEqual(timings[1]['order'], list(reversed(timings[0]['order'])))

    def test_prepare_bound_manifest_rebuilds_full_ordered_declarations(self):
        with forbid_algorithms(), fixture() as fx:
            manifest = runner.bound_manifest(fx['manifest_path'])
            records, rules = runner.records_from(fx['bundle'])
            self.assertEqual((manifest['records'], manifest['rules']), (records, rules))
            self.assertEqual(manifest['counts'], {'drawings': 1, 'scenes': 1, 'diagnostics': 2, 'rule_cases': 1})
            self.assertEqual(manifest['formal_groups_before_freeze'], 0)
            self.assertEqual(manifest['resources']['algorithm_runs'], 0)
            self.assertEqual(manifest['resources']['comparisons_per_group'], 4)
            self.assertEqual(manifest['rules'][0]['cases'][0]['id'], 'synthetic-rule')

    def test_loader_uses_separately_parsed_complete_saved_outputs(self):
        with fixture() as fx:
            row = fx['manifest']['records'][0]
            pairs = runner.load_drawing(fx['manifest'], row)
            self.assertEqual([pair[0]['kind'] for pair in pairs], ['production', 'diagnostic', 'diagnostic'])
            self.assertEqual([pair[0]['index'] for pair in pairs], [None, 0, 1])
            for identity, expected, actual, offset, fingerprint in pairs:
                self.assertEqual(expected, actual)
                self.assertIsNot(expected, actual)
                self.assertEqual(fingerprint, runner.digest(actual))
            self.assertEqual(pairs[0][0]['input_sha256'], row['scenes'][0]['raw_sha256'])

    def test_execute_then_saved_check_never_reruns_groups_comparator_or_algorithms(self):
        with forbid_algorithms(), fixture() as fx:
            with patch.object(runner, 'legacy_group', wraps=runner.legacy_group) as old, \
                    patch.object(runner, 'canonical_group', wraps=runner.canonical_group) as new:
                summary = runner.execute(fx['manifest_path'], fx['report_path'])
            self.assertEqual((old.call_count, new.call_count), (7, 7))
            self.assertEqual(summary['work']['timed_groups'], 12)
            self.assertEqual(summary['work']['timed_actual_comparisons'], 48)
            self.assertEqual(summary['work']['untimed_rule_cases'], 1)
            self.assertEqual(summary['work']['untimed_rule_comparisons'], 2)
            with patch.object(runner, 'legacy_group', side_effect=AssertionError('legacy rerun')), \
                    patch.object(runner, 'canonical_group', side_effect=AssertionError('new rerun')), \
                    patch.object(runner, 'FrozenJSONExpectation', side_effect=AssertionError('comparator rerun')):
                result = runner.check(fx['manifest_path'], fx['report_path'], fx['check_path'])
            self.assertTrue(result['passed'])
            self.assertEqual(result['timed_group_reruns'], 0)
            self.assertEqual(result['new_comparator_reruns'], 0)
            self.assertEqual(result['algorithm_runs'], 0)

    def test_one_declared_rule_uses_one_untimed_comparison_per_version(self):
        with fixture() as fx:
            batch = fx['manifest']['rules'][0]
            with patch.object(runner, 'perf_counter_ns', side_effect=AssertionError('rule timing')), \
                    patch.object(runner, 'legacy_group', wraps=runner.legacy_group) as old, \
                    patch.object(runner, 'canonical_group', wraps=runner.canonical_group) as new:
                rows = runner.run_rules(fx['manifest'], batch)
            runner.verify_rules(fx['manifest'], batch, rows)
            self.assertEqual((old.call_count, new.call_count), (1, 1))
            self.assertEqual(old.call_args.kwargs, {'copies': 1})
            self.assertEqual(new.call_args.kwargs, {'copies': 1})
            self.assertEqual(len(rows[0]['canonical_hashes']), 1)

    def test_missing_scenario_or_conditional_fails_before_benchmarking(self):
        for field in ('expected_reference', 'actual_reference'):
            for missing in ('scenario', 'conditional'):
                with self.subTest(field=field, missing=missing), fixture() as fx:
                    def remove(body):
                        """Remove one declared case from a newly bound source body."""
                        runs = body['result']['runs']
                        runs.clear() if missing == 'scenario' else runs[0]['diagnostics'].pop()
                    row = changed_reference(fx, fx['manifest']['records'][0], field, remove)
                    with self.assertRaises(AssertionError):
                        runner.load_drawing(fx['manifest'], row)

    def test_wrong_conditional_input_hash_and_duplicate_index_are_rejected(self):
        for defect in ('input_sha256', 'index'):
            with self.subTest(defect=defect), fixture() as fx:
                def alter(body):
                    """Keep coverage intact while changing correspondence or ordering."""
                    body['result']['runs'][0]['diagnostics'][1][defect] = 'wrong' if defect == 'input_sha256' else 0
                row = changed_reference(fx, fx['manifest']['records'][0], 'actual_reference', alter)
                with self.assertRaises(AssertionError):
                    runner.load_drawing(fx['manifest'], row)

    def test_saved_verifier_rejects_full_body_and_fingerprint_mutations(self):
        for defect in ('nested', 'fingerprint'):
            with self.subTest(defect=defect), fixture() as fx:
                original = fx['manifest']['records'][0]
                saved = runner.run_drawing(fx['manifest'], original, 0)
                def alter(body):
                    """Change a deep result field or a previously saved SHA receipt."""
                    run = body['result']['runs'][0]
                    if defect == 'nested':
                        run['result']['phases'][0]['trace']['valid'] = 1
                    else:
                        run['timings'][0]['old_sha256'] = '0' * 64
                field = 'actual_reference' if defect == 'nested' else 'expected_reference'
                row = changed_reference(fx, original, field, alter)
                with self.assertRaises(AssertionError):
                    runner.verify_drawing(fx['manifest'], row, saved, 0)

    def test_invalid_timing_type_sign_order_repeats_and_hashes_fail(self):
        fingerprint = runner.digest({'v': 1})
        timings = runner.paired({'v': 1}, {'v': 1}, 'fixture', 0, fingerprint)
        mutations = [lambda x: x[0].update(legacy_ns=True),
                     lambda x: x[0].update(canonical_ns=-1),
                     lambda x: x[0].update(order=['canonical', 'legacy']),
                     lambda x: x.pop(), lambda x: x[1].update(repeat=0),
                     lambda x: x[0]['canonical_hashes'].pop(),
                     lambda x: x[0]['legacy_hashes'].__setitem__(0, 'wrong')]
        for i, mutate in enumerate(mutations):
            with self.subTest(mutation=i):
                changed = deepcopy(timings)
                mutate(changed)
                with self.assertRaises(AssertionError):
                    runner.verify_timing(changed, fingerprint, 0)

    def test_missing_or_duplicate_saved_comparison_identity_fails(self):
        with fixture() as fx:
            row = fx['manifest']['records'][0]
            saved = runner.run_drawing(fx['manifest'], row, 0)
            missing = deepcopy(saved)
            missing['rows'].pop()
            repeated = deepcopy(saved)
            repeated['rows'][2] = deepcopy(repeated['rows'][1])
            wrong_hash = deepcopy(saved)
            wrong_hash['rows'][0]['input_sha256'] = 'wrong'
            for changed in (missing, repeated, wrong_hash):
                with self.subTest(changed=changed['rows']), self.assertRaises(AssertionError):
                    runner.verify_drawing(fx['manifest'], row, changed, 0)

    def test_changed_source_or_direct_input_invalidates_manifest(self):
        for name in ('synthetic-source.py', 'synthetic-parent.json'):
            with self.subTest(name=name), fixture() as fx:
                with (fx['root'] / name).open('ab') as stream:
                    stream.write(b'\nchanged')
                with self.assertRaises(AssertionError):
                    runner.bound_manifest(fx['manifest_path'])

    def test_prepare_execute_and_check_never_overwrite_existing_artifacts(self):
        with fixture() as fx:
            runner.execute(fx['manifest_path'], fx['report_path'])
            runner.check(fx['manifest_path'], fx['report_path'], fx['check_path'])
            calls = [(fx['manifest_path'], lambda: runner.prepare(fx['manifest_path'])),
                     (fx['report_path'], lambda: runner.execute(fx['manifest_path'], fx['report_path'])),
                     (fx['check_path'], lambda: runner.check(fx['manifest_path'], fx['report_path'], fx['check_path']))]
            for path, call in calls:
                before = runner.checksum(path)
                with self.subTest(path=path.name), self.assertRaises(AssertionError):
                    call()
                self.assertEqual(runner.checksum(path), before)

    def test_changed_upstream_gzip_bytes_are_rejected_before_parsing(self):
        with fixture() as fx:
            row = fx['manifest']['records'][0]
            path = fx['root'] / row['actual_reference']['path']
            with path.open('ab') as stream:
                stream.write(b'changed')
            with self.assertRaisesRegex(AssertionError, 'artifact bytes changed'):
                runner.load_drawing(fx['manifest'], row)
            with self.assertRaises(AssertionError):
                runner.drift(fx['manifest'])

    def test_saved_report_rejects_omitted_or_duplicate_checkpoint_references(self):
        for defect in ('omitted', 'duplicate'):
            with self.subTest(defect=defect), fixture() as fx:
                runner.execute(fx['manifest_path'], fx['report_path'])
                report = runner.read_report(fx['report_path'])
                if defect == 'omitted':
                    report['checkpoints'].clear()
                else:
                    report['rule_checkpoints'][0] = deepcopy(report['checkpoints'][0])
                altered = fx['publish'](report, 'altered-report')
                with self.assertRaises(AssertionError):
                    runner.check(fx['manifest_path'], fx['root'] / altered['path'], fx['check_path'])
                self.assertFalse(fx['check_path'].exists())

    def test_saved_report_rejects_summary_scope_and_execution_mutations(self):
        mutations = [lambda r: r['summary']['work'].update(timed_groups=999),
                     lambda r: r.update(scope='unjustified whole workflow speedup'),
                     lambda r: r['execution'].update(main_wall_ns=True),
                     lambda r: r['execution'].update(main_wall_ns=0),
                     lambda r: r['execution'].update(algorithm_runs=1)]
        with fixture() as fx:
            runner.execute(fx['manifest_path'], fx['report_path'])
            original = runner.read_report(fx['report_path'])
            for i, mutate in enumerate(mutations):
                altered = deepcopy(original)
                mutate(altered)
                ref = fx['publish'](altered, 'bad-metadata')
                with self.subTest(mutation=i), self.assertRaises(AssertionError):
                    runner.check(fx['manifest_path'], fx['root'] / ref['path'], fx['check_path'])
                self.assertFalse(fx['check_path'].exists())

    def test_partial_failure_keeps_checkpoint_and_complete_mismatch_evidence(self):
        with fixture() as fx:
            error = EquivalenceMismatch({'full': [1]}, {'full': [2]}, {'rule': 'synthetic-rule'})
            with patch.object(runner, 'run_rules', side_effect=error), self.assertRaises(EquivalenceMismatch):
                runner.execute(fx['manifest_path'], fx['report_path'])
            directory = fx['report_path'].parent / 'comparison-checkpoints'
            failures = list(directory.glob('failure-*.json.gz'))
            self.assertEqual(len(failures), 1)
            saved = runner.read_report(failures[0])
            self.assertFalse(saved['complete'])
            self.assertEqual(saved['evidence'], error.evidence)
            self.assertEqual(saved['context'], {'experiment': runner.VERSION,
                'phase': 'rule', 'batch': fx['manifest']['rules'][0]})
            self.assertEqual(len(list(directory.glob('000-*.json.gz'))), 1)
            self.assertFalse(fx['report_path'].exists())
            with self.assertRaisesRegex(AssertionError, 'fresh output paths'):
                runner.execute(fx['manifest_path'], fx['report_path'])

    def test_rule_identity_literal_input_and_complete_results_are_verified(self):
        for defect in ('identity', 'literal_input', 'complete_result', 'saved_hash'):
            with self.subTest(defect=defect), fixture() as fx:
                manifest, original = fx['manifest'], fx['manifest']['rules'][0]
                saved = runner.run_rules(manifest, original)
                batch = deepcopy(original)
                if defect == 'saved_hash':
                    saved[0]['canonical_hashes'] = ['wrong']
                else:
                    body = runner.bound_reference(original['expected_reference'])
                    if defect == 'identity':
                        body['rows'][0]['source_case_sha256'] = 'wrong'
                    elif defect == 'literal_input':
                        for field in ('baseline', 'outcome'):
                            body['rows'][0][field]['original_input']['states']['A'] = '0111'
                    else:
                        body['rows'][0]['baseline']['phases'][0]['trace']['valid'] = 1
                    batch['expected_reference'] = fx['publish'](body, 'old-altered-rule')
                    batch['actual_reference'] = fx['publish'](body, 'new-altered-rule')
                with self.assertRaises(AssertionError):
                    runner.verify_rules(manifest, batch, saved)


if __name__ == '__main__':
    unittest.main()
