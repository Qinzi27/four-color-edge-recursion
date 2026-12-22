"""Synthetic calibration for owned-closure freezing, replay and paired timing."""

from contextlib import ExitStack
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import quaternary_triangle_saturation_owned_contacts as owned_contacts
from scripts import quaternary_triangle_saturation_prefilter_contacts as old_contacts
from scripts import validate_quaternary_triangle_saturation_owned as runner
from tests.test_quaternary_triangle_saturation import triangle_document
from tests.test_quaternary_triangle_saturation_contacts import chain_document


class OwnedRunnerTests(unittest.TestCase):
    """Only small synthetic fixtures are evaluated before the formal freeze."""

    @classmethod
    def setUpClass(cls):
        """Prepare a raw K4 scene, one declared trial and one rule regression."""
        cls.raw = triangle_document()
        cls.expected = runner.previous.solve_prefilter_triangle_saturation(cls.raw)
        cls.conditional = triangle_document(states={s: '0111' for s in ['A', 'B', 'C']})
        cls.conditional_outcome = runner.previous.propagate_prefilter_contacts(cls.conditional)
        cls.entry = {'scenario': 'fixture', 'raw_document': cls.raw, 'result': cls.expected}
        cls.conditions = {'fixture': [{'input': cls.conditional, 'outcome': cls.conditional_outcome}]}
        cls.row = {'key': 'fixture', 'geometry': None, 'eligibility': 'ready',
                   'scenes': [{'id': 'fixture'}], 'diagnostic_counts': {'fixture': 1}}
        cls.rule = {'id': 'fixture-rule', 'family': 'synthetic', 'source_case_sha256': 'source-fixture',
                    'document': cls.conditional, 'input_sha256': runner.digest(cls.conditional)}
        with patch.object(runner, 'context', return_value=([cls.entry], cls.conditions)):
            cls.saved = runner.run_drawing({}, cls.row, 0)
        cls.rule_rows = runner.rule_batch([cls.rule])

    def context_patch(self):
        """Supply synthetic already-bound data without accessing formal archives."""
        return patch.object(runner, 'context', return_value=([self.entry], self.conditions))

    def temporary_manifest(self):
        """Describe one synthetic drawing/rule for end-to-end file tests."""
        return {'source_sha256': {}, 'input_sha256': {}, 'records': [self.row],
                'rules': [self.rule], 'environment': runner.environment(),
                'counts': {'drawings': 1, 'scenes': 1, 'diagnostics': 1, 'rule_cases': 1}}

    def file_patches(self, manifest):
        """Use temporary-file references while retaining actual hash checking."""
        stack = ExitStack()
        stack.enter_context(patch.object(runner, 'bound_manifest', return_value=manifest))
        stack.enter_context(patch.object(runner, 'sources', return_value={}))
        stack.enter_context(patch.object(runner, 'INPUT_PATHS', ()))
        stack.enter_context(self.context_patch())

        def reference(path):
            """Create a synthetic private temp reference, never a public artifact."""
            return {'path': str(path), 'sha256': runner.checksum(path)}

        def load_reference(ref):
            """Bind the full temporary artifact bytes before parsing."""
            path = Path(ref['path'])
            runner.same(runner.checksum(path), ref['sha256'], 'test artifact byte hash')
            return runner.read_report(path)

        stack.enter_context(patch.object(runner, 'reference', side_effect=reference))
        stack.enter_context(patch.object(runner, 'bound_reference', side_effect=load_reference))
        return stack

    def seed_checkpoints(self, root, manifest, output_name='run.json.gz'):
        """Write complete synthetic shards so resumption need not execute code."""
        manifest_path = root / 'manifest.json'
        if not manifest_path.exists():
            runner.write_atomic(manifest_path, manifest)
        output = root / output_name
        directory = root / (output.name.removesuffix('.json.gz') + '-checkpoints')
        mh = runner.checksum(manifest_path)
        runner.write_atomic(directory / '000-fixture.json.gz',
                            {'manifest_sha256': mh, 'record_sha256': runner.digest(self.row),
                             'result': self.saved})
        runner.write_atomic(directory / 'rules-00000.json.gz',
                            {'manifest_sha256': mh, 'input_sha256': runner.digest([self.rule]),
                             'rows': self.rule_rows})
        return manifest_path, output, directory

    def test_declaration_freezes_every_literal_rule_input_without_execution(self):
        """Generating 6,120 input records is declaration, not running the cases."""
        with patch.object(runner, 'propagate_owned_contacts', side_effect=AssertionError('producer')), \
             patch.object(runner.previous, 'propagate_prefilter_contacts', side_effect=AssertionError('old')):
            cases = runner.rule_inputs()
        self.assertEqual(len(cases), 6120)
        self.assertEqual(len({case['id'] for case in cases}), 6120)
        self.assertTrue(any('0000' in case['document']['states'].values() for case in cases))
        for case in cases:
            self.assertEqual(case['input_sha256'], runner.digest(case['document']))
            self.assertEqual(set(case['document']['states']), set(case['document']['sides']))
            self.assertIsInstance(case['document']['equal_names'], list)

    def test_conversion_preserves_extras_and_explicit_empty_equalities(self):
        """Domain encoding retains unknown colors and caller-owned source data."""
        source = {'id': 'synthetic', 'family': 'synthetic', 'document': {**self.raw, 'note': ['retained']},
                  'domains': [[1, 2, 3, 4], [2, 3, 4], [], [4]], 'equal_names': []}
        before = deepcopy(source)
        with patch.object(runner.previous, 'rule_cases', return_value=[source]):
            case = runner.rule_inputs()[0]
        self.assertEqual(case['document']['states'], {'T': '1111', 'A': '0111', 'B': '0000', 'C': '0002'})
        self.assertEqual(case['document']['equal_names'], [])
        self.assertEqual(case['document']['note'], ['retained'])
        case['document']['note'].clear()
        self.assertEqual(source, before)

    def test_rule_templates_with_anchors_or_states_are_rejected(self):
        """Future template changes cannot silently have prior premises replaced."""
        for field in ('anchors', 'states'):
            source = {'id': 'bad', 'family': 'synthetic', 'document': {**self.raw, field: {}},
                      'domains': [[1, 2, 3, 4]] * 4, 'equal_names': []}
            with patch.object(runner.previous, 'rule_cases', return_value=[source]):
                with self.assertRaisesRegex(AssertionError, 'anchors or states'):
                    runner.rule_inputs()

    def test_copy_formula_matches_actual_direct_old_and_owned_calls(self):
        """Count the closure module calls, excluding lower-level copy recursion."""
        for document in (self.raw, self.conditional, chain_document()):
            with patch.object(old_contacts, 'deepcopy', wraps=deepcopy) as old_copy:
                old = old_contacts.propagate_prefilter_contacts(document)
            with patch.object(owned_contacts, 'deepcopy', wraps=deepcopy) as new_copy:
                new = owned_contacts.propagate_owned_contacts(document)
            self.assertEqual(new, old)
            counts = runner.copy_counts(new, producer=False)
            self.assertEqual(old_copy.call_count, counts['old_direct_deepcopies'])
            self.assertEqual(new_copy.call_count, counts['new_direct_deepcopies'])
            self.assertEqual(old_copy.call_count - new_copy.call_count, counts['outer_rounds'])

    def test_paired_baseline_is_prefilter_and_rule_calls_are_untimed(self):
        """No unprefiltered producer, detector replay or profile is introduced."""
        with self.context_patch(), \
             patch.object(runner.previous, 'solve_triangle_saturation', side_effect=AssertionError('wrong baseline')), \
             patch.object(runner.previous, 'propagate_saturation_contacts', side_effect=AssertionError('wrong closure')):
            saved = runner.run_drawing({}, self.row, 1)
        self.assertEqual(saved['runs'][0]['timings'][0]['order'], ['new', 'old'])
        self.assertEqual(saved['runs'][0]['result'], self.expected)
        self.assertNotIn('timings', self.rule_rows[0])
        self.assertEqual(self.rule_rows[0]['outcome'], self.rule_rows[0]['baseline'])

    def test_saved_drawing_checks_disable_all_live_implementations(self):
        """Saved full output verification never executes coloring or propagation."""
        with self.context_patch(), \
             patch.object(runner, 'solve_owned_triangle_saturation', side_effect=AssertionError('new')), \
             patch.object(runner, 'propagate_owned_contacts', side_effect=AssertionError('new closure')), \
             patch.object(runner.previous, 'solve_prefilter_triangle_saturation', side_effect=AssertionError('old')), \
             patch.object(runner.previous, 'propagate_prefilter_contacts', side_effect=AssertionError('old closure')):
            runner.verify_drawing({}, self.row, self.saved, 0)
            runner.verify_rules([self.rule], self.rule_rows)

    def test_drawing_omissions_nested_changes_and_copy_tampering_reject(self):
        """Final colors alone cannot conceal changed phases or missing trials."""
        damaged = []
        omitted = deepcopy(self.saved)
        omitted['runs'] = []
        damaged.append(omitted)
        nested = deepcopy(self.saved)
        nested['runs'][0]['result']['run']['phases'][0]['kind'] = 'tampered'
        damaged.append(nested)
        conditional = deepcopy(self.saved)
        conditional['runs'][0]['diagnostics'] = []
        damaged.append(conditional)
        copies = deepcopy(self.saved)
        copies['runs'][0]['copy_counts']['new_direct_deepcopies'] += 1
        damaged.append(copies)
        boolean = deepcopy(self.saved)
        boolean['runs'][0]['diagnostics'][0]['index'] = False
        damaged.append(boolean)
        with self.context_patch():
            for saved in damaged:
                with self.assertRaises(AssertionError):
                    runner.verify_drawing({}, self.row, saved, 0)

    def test_rule_saved_replay_binds_premises_full_baseline_and_copies(self):
        """A fresh stored hash cannot conceal altered rule input or one outcome."""
        for field in ('input_sha256', 'source_case_sha256', 'baseline_sha256', 'outcome_sha256'):
            bad = deepcopy(self.rule_rows)
            bad[0][field] = 'changed'
            with self.subTest(field=field), self.assertRaises(AssertionError):
                runner.verify_rules([self.rule], bad)
        bad = deepcopy(self.rule_rows)
        bad[0]['baseline']['status'] = 'changed'
        bad[0]['baseline_sha256'] = runner.digest(bad[0]['baseline'])
        with self.assertRaises(AssertionError):
            runner.verify_rules([self.rule], bad)
        with self.assertRaises(AssertionError):
            runner.verify_rules([self.rule], [])

    def test_summary_keeps_copy_scope_separate_from_repeated_timings(self):
        """One-execution counts are not multiplied by timed repeats or versions."""
        result = runner.summary([runner.compact(self.saved)], runner.compact_rules(self.rule_rows))
        self.assertEqual(result['production']['items'], 1)
        self.assertEqual(result['diagnostics']['items'], 1)
        self.assertEqual(result['rules']['cases'], 1)
        self.assertEqual(result['production']['copy_counts'], self.saved['runs'][0]['copy_counts'])
        self.assertEqual(len(result['production']['paired_repetitions']), 2)
        empty = runner.summary([], [])
        self.assertEqual(empty['rules']['copy_counts'], dict.fromkeys(runner.COPY_FIELDS, 0))
        self.assertIsNone(empty['production']['median_item_ratio'])

    def test_context_binds_prefilter_and_profile_full_saved_outputs(self):
        """An independently changed parent checkpoint cannot become a baseline."""
        row = {**self.row, 'prefilter_reference': {'kind': 'prefilter'},
               'profile_reference': {'kind': 'profile'}, 'prefilter_record_sha256': 'pr',
               'profile_record_sha256': 'qr'}
        manifest = {'direct_archive_hashes': {'prefilter': 'pm', 'profile': 'qm'}}
        parent = {'result': {'key': 'fixture', 'runs': [{'scenario': 'fixture', 'result': self.expected}]}}
        saved = {'prefilter': {**parent, 'manifest_sha256': 'pm', 'record_sha256': 'pr'},
                 'profile': {**deepcopy(parent), 'manifest_sha256': 'qm', 'record_sha256': 'qr'}}
        with patch.object(runner.previous, 'context', return_value=([self.entry], self.conditions)), \
             patch.object(runner, 'bound_reference', side_effect=lambda ref: saved[ref['kind']]):
            runner.context(manifest, row)
            saved['profile']['result']['runs'][0]['result']['run']['phases'][0]['kind'] = 'changed'
            with self.assertRaises(AssertionError):
                runner.context(manifest, row)

    def test_valid_drawing_and_rule_shards_resume_without_execution(self):
        """Both checkpoint granularities retain their complete replay contracts."""
        manifest = self.temporary_manifest()
        with TemporaryDirectory() as folder:
            mp, output, _ = self.seed_checkpoints(Path(folder), manifest)
            with self.file_patches(manifest), \
                 patch.object(runner, 'run_drawing', side_effect=AssertionError('rerun drawing')), \
                 patch.object(runner, 'rule_batch', side_effect=AssertionError('rerun rule')):
                runner.execute(mp, output)
            saved = runner.read_report(output)
            self.assertEqual(saved['execution']['resumed_drawings'], 1)
            self.assertEqual(saved['execution']['resumed_rule_batches'], 1)
            self.assertEqual(saved['summary']['rules']['cases'], 1)
            with self.assertRaises(AssertionError):
                runner.execute(mp, output)

    def test_corrupt_resume_retains_failure_and_never_writes_completed_report(self):
        """A malformed existing shard is preserved with a new failure artifact."""
        manifest = self.temporary_manifest()
        with TemporaryDirectory() as folder:
            root = Path(folder)
            mp, output = root / 'manifest.json', root / 'bad.json.gz'
            runner.write_atomic(mp, manifest)
            directory = root / 'bad-checkpoints'
            cp = directory / '000-fixture.json.gz'
            runner.write_atomic(cp, {'manifest_sha256': runner.checksum(mp),
                                    'record_sha256': 'changed', 'result': self.saved})
            before = cp.read_bytes()
            with self.file_patches(manifest), self.assertRaises(AssertionError):
                runner.execute(mp, output)
            self.assertFalse(output.exists())
            self.assertEqual(cp.read_bytes(), before)
            failures = list(directory.glob('failure-*.json.gz'))
            self.assertEqual(len(failures), 1)
            self.assertFalse(runner.read_report(failures[0])['complete'])

    def test_full_saved_check_runs_no_algorithms_and_rejects_false_timing_scope(self):
        """Report reconstruction validates timing semantics as well as values."""
        manifest = self.temporary_manifest()
        with TemporaryDirectory() as folder:
            root = Path(folder)
            mp, report, _ = self.seed_checkpoints(root, manifest)
            with self.file_patches(manifest):
                runner.execute(mp, report)
                with patch.object(runner, 'solve_owned_triangle_saturation', side_effect=AssertionError('new')), \
                     patch.object(runner, 'propagate_owned_contacts', side_effect=AssertionError('new closure')), \
                     patch.object(runner.previous, 'solve_prefilter_triangle_saturation', side_effect=AssertionError('old')), \
                     patch.object(runner.previous, 'propagate_prefilter_contacts', side_effect=AssertionError('old closure')), \
                     patch.object(runner.previous, 'find_triangle_saturations_prefilter', side_effect=AssertionError('detector')):
                    result = runner.check(mp, report, root / 'checked.json')
                    self.assertTrue(result['passed'])
                    self.assertEqual(result['producer_reruns'], 0)
                    tampered = runner.read_report(report)
                    tampered['execution']['timing_scope'] = 'claimed profiled timings'
                    bad_path = root / 'bad-report.json'
                    runner.write_atomic(bad_path, tampered)
                    with self.assertRaisesRegex(AssertionError, 'timing scope'):
                        runner.check(mp, bad_path, root / 'bad-check.json')

    def test_prepare_writes_full_rule_input_freeze_before_any_live_work(self):
        """Mock only parent metadata; any accidental producer call fails closed."""
        bundles = {'prefilter': {'manifest_sha256': 'prefilter',
                                'manifest': {'archive_hashes': {'production': 'p', 'support': 's'}, 'histories': []}},
                   'profile': {'manifest_sha256': 'profile'}}
        counts = {'drawings': 537, 'scenes': 975, 'diagnostics': 1846, 'rule_cases': 6120}
        with TemporaryDirectory() as folder:
            path = Path(folder) / 'manifest.json.gz'
            with patch.object(runner, 'sources', return_value={}), \
                 patch.object(runner, 'INPUT_PATHS', ()), \
                 patch.object(runner, 'archives', return_value=bundles), \
                 patch.object(runner, 'records_from', return_value=[self.row]), \
                 patch.object(runner, 'rule_inputs', return_value=[self.rule]), \
                 patch.object(runner, 'inventory', return_value=counts), \
                 patch.object(runner, 'run_drawing', side_effect=AssertionError('before freeze')), \
                 patch.object(runner, 'rule_batch', side_effect=AssertionError('before freeze')):
                runner.prepare(path)
            saved = runner.read_report(path)
            self.assertEqual(saved['rules'], [self.rule])
            self.assertEqual(saved['rules_sha256'], runner.digest([self.rule]))
            self.assertEqual(saved['producer_or_propagator_runs_before_freeze'], 0)


if __name__ == '__main__':
    unittest.main()
