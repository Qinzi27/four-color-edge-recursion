"""Small workflow-cost calibrations; never read or replay the formal corpus.

The file tests mock only archive binding and context. They retain actual atomic
publication, byte hashes, the owned saved checker, and nested-output comparison.
Temporary references are relative and never persist outside each test.
"""

from contextlib import ExitStack, redirect_stdout
from copy import deepcopy
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import validate_quaternary_workflow_cost as runner
from scripts.quaternary_stage_timer import TimerLedger, rebuild, verify
from tests.test_quaternary_triangle_saturation import triangle_document


owned = runner.owned


def without_timings(value):
    """Remove nondeterministic clock fields only, retaining all scientific fields."""
    if isinstance(value, dict):
        return {key: without_timings(item) for key, item in value.items()
                if key not in ('old_seconds', 'new_seconds')}
    if isinstance(value, list):
        return [without_timings(item) for item in value]
    return value


class WorkflowCostTests(unittest.TestCase):
    """Bind a single synthetic K4 scene, conditional trial, and rule regression."""

    @classmethod
    def setUpClass(cls):
        """Construct independent expected old outputs before instrumented runs."""
        cls.raw = triangle_document()
        cls.expected = owned.previous.solve_prefilter_triangle_saturation(cls.raw)
        cls.conditional = triangle_document(states={s: '0111' for s in ['A', 'B', 'C']})
        cls.conditional_outcome = owned.previous.propagate_prefilter_contacts(cls.conditional)
        cls.entry = {'scenario': 'fixture', 'raw_document': cls.raw, 'result': cls.expected}
        cls.conditions = {'fixture': [{'input': cls.conditional, 'outcome': cls.conditional_outcome}]}
        cls.row = {'key': 'fixture', 'geometry': None, 'eligibility': 'ready',
                   'scenes': [{'id': 'fixture'}], 'diagnostic_counts': {'fixture': 1}}
        cls.rule = {'id': 'fixture-rule', 'family': 'synthetic', 'source_case_sha256': 'source-fixture',
                    'document': cls.conditional, 'input_sha256': runner.digest(cls.conditional)}

    def context_patch(self):
        """Replace archive I/O while preserving complete expected output bodies."""
        return patch.object(owned, 'context', return_value=([self.entry], self.conditions))

    def parent_manifest(self):
        """Return fresh containers so mutations never leak between fixtures."""
        return deepcopy({'source_sha256': {}, 'input_sha256': {}, 'records': [self.row],
                         'rules': [self.rule], 'environment': owned.environment(),
                         'counts': {'drawings': 1, 'scenes': 1, 'diagnostics': 1, 'rule_cases': 1}})

    def file_patches(self, root, parent):
        """Isolate ancestry but retain real hashing, JSON/gzip I/O and checkers."""
        stack = ExitStack()
        stack.enter_context(patch.object(runner, 'ROOT', root))
        stack.enter_context(patch.object(owned, 'ROOT', root))
        stack.enter_context(patch.object(runner, 'PARENT_PATHS', ('parent.json',)))
        stack.enter_context(patch.object(runner, 'sources', return_value={}))
        stack.enter_context(patch.object(runner, 'parent', return_value=parent))
        stack.enter_context(patch.object(owned, 'bound_manifest', return_value=parent))
        stack.enter_context(patch.object(owned, 'sources', return_value={}))
        stack.enter_context(patch.object(owned, 'INPUT_PATHS', ()))
        stack.enter_context(self.context_patch())
        stack.enter_context(redirect_stdout(StringIO()))

        def reference(path):
            """Keep synthetic references portable and bind actual artifact bytes."""
            return {'path': path.relative_to(root).as_posix(), 'sha256': runner.checksum(path)}

        def bound_reference(ref):
            """Check bytes before exposing the full saved value to the verifier."""
            path = root / ref['path']
            runner.same(runner.checksum(path), ref['sha256'], 'test artifact byte hash')
            return runner.read_report(path)

        for module in (runner, owned):
            stack.enter_context(patch.object(module, 'reference', side_effect=reference))
            stack.enter_context(patch.object(module, 'bound_reference', side_effect=bound_reference))
        return stack

    def forbid_algorithms(self):
        """Fail if a saved-data check reruns any producer, closure or detector."""
        stack = ExitStack()
        for module, name in ((owned, 'solve_owned_triangle_saturation'),
                             (owned, 'propagate_owned_contacts'),
                             (owned.previous, 'solve_prefilter_triangle_saturation'),
                             (owned.previous, 'propagate_prefilter_contacts'),
                             (owned.previous, 'solve_triangle_saturation'),
                             (owned.previous, 'propagate_saturation_contacts'),
                             (owned.previous, 'find_triangle_saturations_prefilter')):
            stack.enter_context(patch.object(module, name, side_effect=AssertionError('algorithm rerun')))
        return stack

    def prepare_files(self, root, parent):
        """Freeze a synthetic parent and use the real new prepare implementation."""
        runner.write_atomic(root / 'parent.json', parent)
        manifest_path, report_path = root / 'manifest.json', root / 'cost.json.gz'
        runner.prepare(manifest_path)
        return manifest_path, report_path

    def test_instrumented_drawing_matches_owned_except_elapsed_seconds(self):
        """AB/BA and complete trace identity survive the added outer clocks."""
        for number in (0, 1):
            with self.subTest(number=number), self.context_patch():
                baseline = owned.run_drawing({}, self.row, number)
                ledger = TimerLedger()
                measured = runner.run_drawing(ledger, {}, self.row, number)
                owned.verify_drawing({}, self.row, measured, number)
            self.assertEqual(without_timings(measured), without_timings(baseline))
            stages = verify(ledger.finish())['stages']
            self.assertEqual({name: row['count'] for name, row in stages.items()},
                {'archive_context': 1, 'paired_expected_hash': 2, 'production_old': 2,
                 'production_owned': 2, 'diagnostic_old': 2, 'diagnostic_owned': 2,
                 'paired_compare_hash': 8})
            self.assertEqual(measured['runs'][0]['timings'][0]['order'],
                             ['old', 'new'] if number == 0 else ['new', 'old'])

    def test_rule_batch_matches_owned_complete_outputs_and_real_verifier(self):
        """Both rule implementations still run once with unchanged full evidence."""
        baseline = owned.rule_batch([self.rule])
        ledger = TimerLedger()
        with patch.object(owned.previous, 'propagate_prefilter_contacts',
                          wraps=owned.previous.propagate_prefilter_contacts) as old, \
             patch.object(owned, 'propagate_owned_contacts', wraps=owned.propagate_owned_contacts) as new:
            measured = runner.rule_batch(ledger, [self.rule])
        self.assertEqual((old.call_count, new.call_count), (1, 1))
        self.assertEqual(measured, baseline)
        with self.forbid_algorithms():
            owned.verify_rules([self.rule], measured)
        self.assertEqual({k: v['count'] for k, v in ledger.finish()['stages'].items()},
                         {'rule_old': 1, 'rule_owned': 1, 'rule_compare_hash': 1})

    def test_paired_order_and_original_object_lifetime(self):
        """The first new object is retained; every complete result is compared."""
        for parity in (0, 1):
            calls, returns = [], []
            def old():
                """Return a fresh baseline object and record its position."""
                calls.append('old')
                return {'nested': [1]}
            def new():
                """Retain each independent new object for identity calibration."""
                calls.append('new')
                result = {'nested': [1]}
                returns.append(result)
                return result
            ledger = TimerLedger()
            result, timing = runner.paired(ledger, 'production', old, new, {'nested': [1]}, parity)
            self.assertIs(result, returns[0])
            self.assertEqual(calls, ['old', 'new', 'new', 'old'] if parity == 0
                             else ['new', 'old', 'old', 'new'])
            owned.previous.verify_timing(timing, {'nested': [1]}, parity)
            self.assertEqual(ledger.finish()['stages']['paired_compare_hash']['count'], 4)

    def test_end_to_end_execute_and_saved_only_check(self):
        """Real original checker reopens all saved shards without running algorithms."""
        parent = self.parent_manifest()
        with TemporaryDirectory() as folder:
            root = Path(folder)
            with self.file_patches(root, parent):
                manifest, report = self.prepare_files(root, parent)
                with patch.object(owned, 'solve_owned_triangle_saturation',
                                  wraps=owned.solve_owned_triangle_saturation) as producer, \
                     patch.object(owned, 'propagate_owned_contacts',
                                  wraps=owned.propagate_owned_contacts) as closure:
                    result = runner.execute(manifest, report)
                self.assertEqual((producer.call_count, closure.call_count), (2, 3))
                receipt = runner.read_report(report)
                self.assertEqual(receipt['algorithm_calls'],
                                 {'production': 4, 'diagnostic': 4, 'rule': 2, 'oracle': 0})
                self.assertGreaterEqual(result['wall_seconds'], result['main_seconds'])
                with self.forbid_algorithms():
                    checked = runner.check(manifest, report, root / 'checked.json')
                self.assertTrue(checked['passed'])
                self.assertEqual((checked['algorithm_reruns'], checked['oracle_searches']), (0, 0))
                self.assertEqual(checked['wall_ns'], checked['measured_ns'] + checked['unassigned_ns'])
                self.assertTrue((root / 'checked-evidence.json').exists())

    def test_prepare_and_bound_manifest_reject_drift_without_execution(self):
        """Inherited declarations, resources and raw parent bytes remain frozen."""
        parent = self.parent_manifest()
        with TemporaryDirectory() as folder:
            root = Path(folder)
            with self.file_patches(root, parent), self.forbid_algorithms():
                manifest, _ = self.prepare_files(root, parent)
                saved = runner.read_report(manifest)
                self.assertEqual(saved['formal_algorithm_calls_before_freeze'], 0)
                self.assertEqual(saved['records_sha256'], runner.digest(parent['records']))
                runner.bound_manifest(manifest)
                changes = [('records_sha256', 'tampered'), ('rules_sha256', 'tampered'),
                           ('phase_order_sha256', 'tampered'),
                           ('scope', 'tampered'), ('oracle_searches', 1),
                           ('formal_algorithm_calls_before_freeze', True),
                           ('counts', {**saved['counts'], 'diagnostics': 2}),
                           ('resources', {}), ('environment', {})]
                for i, (field, value) in enumerate(changes):
                    bad = deepcopy(saved)
                    bad[field] = value
                    path = root / f'bad-manifest-{i}.json'
                    runner.write_atomic(path, bad)
                    with self.subTest(field=field), self.assertRaises(AssertionError):
                        runner.bound_manifest(path)
                before = manifest.read_bytes()
                with self.assertRaises(AssertionError):
                    runner.prepare(manifest)
                self.assertEqual(before, manifest.read_bytes())
                # Raw-byte drift must reject even if the parsed JSON is unchanged.
                with (root / 'parent.json').open('ab') as handle:
                    handle.write(b'\n')
                with self.assertRaisesRegex(AssertionError, 'input drift'):
                    runner.bound_manifest(manifest)

    def test_cost_rejects_ledger_totals_missing_phases_and_call_tampering(self):
        """Recomputing valid arithmetic cannot conceal missing declared work."""
        parent = self.parent_manifest()
        with TemporaryDirectory() as folder:
            root = Path(folder)
            with self.file_patches(root, parent):
                manifest_path, report_path = self.prepare_files(root, parent)
                runner.execute(manifest_path, report_path)
                manifest = runner.read_report(manifest_path)
                receipt = runner.read_report(report_path)
                paired = runner.bound_reference(receipt['outputs']['paired_report'])
                damaged = []
                bad = deepcopy(receipt)
                bad['ledger']['measured_ns'] += 1
                damaged.append(bad)
                bad = deepcopy(receipt)
                bad['ledger']['stages']['saved_check']['count'] = 2
                damaged.append(bad)
                bad = deepcopy(receipt)
                bad['ledger'] = rebuild(bad['ledger']['wall_ns'],
                    [row for row in bad['ledger']['records'] if row['stage'] != 'saved_check'])
                damaged.append(bad)
                bad = deepcopy(receipt)
                bad['algorithm_calls']['oracle'] = 1
                damaged.append(bad)
                bad = deepcopy(receipt)
                bad['main_interval']['start_ns'] = True
                damaged.append(bad)
                bad = deepcopy(receipt)
                bad['ledger']['records'][0]['ok'] = False
                bad['ledger'] = rebuild(bad['ledger']['wall_ns'], bad['ledger']['records'])
                damaged.append(bad)
                with self.forbid_algorithms():
                    for i, bad in enumerate(damaged):
                        with self.subTest(case=i), self.assertRaises((AssertionError, ValueError)):
                            runner.verify_cost(bad, manifest, paired)

    def test_cost_rejects_inner_clock_exceeding_phase_and_resumption(self):
        """The inner old/new clocks must fit their measured outer intervals."""
        parent = self.parent_manifest()
        with TemporaryDirectory() as folder:
            root = Path(folder)
            with self.file_patches(root, parent):
                mp, report = self.prepare_files(root, parent)
                runner.execute(mp, report)
                receipt, manifest = runner.read_report(report), runner.read_report(mp)
                paired = runner.bound_reference(receipt['outputs']['paired_report'])
                bad = deepcopy(paired)
                bad['summary']['production']['paired_repetitions'][0]['old_seconds'] = 1e9
                with self.assertRaisesRegex(AssertionError, 'containing phase'):
                    runner.verify_cost(receipt, manifest, bad)
                bad = deepcopy(paired)
                bad['execution']['resumed_drawings'] = 1
                with self.assertRaisesRegex(AssertionError, 'fresh-work'):
                    runner.verify_cost(receipt, manifest, bad)

    def test_phase_order_and_synchronized_main_clock_tampering_reject(self):
        """Matching counts and matching edited clocks cannot conceal changed boundaries."""
        parent = self.parent_manifest()
        with TemporaryDirectory() as folder:
            root = Path(folder)
            with self.file_patches(root, parent):
                mp, report = self.prepare_files(root, parent)
                runner.execute(mp, report)
                receipt, manifest = runner.read_report(report), runner.read_report(mp)
                paired = runner.bound_reference(receipt['outputs']['paired_report'])
                bad = deepcopy(receipt)
                rows = bad['ledger']['records']
                a = next(i for i, row in enumerate(rows) if row['stage'] == 'production_old')
                b = next(i for i, row in enumerate(rows) if row['stage'] == 'production_owned')
                rows[a]['stage'], rows[b]['stage'] = rows[b]['stage'], rows[a]['stage']
                bad['ledger'] = rebuild(bad['ledger']['wall_ns'], rows)
                with self.assertRaisesRegex(AssertionError, 'phase order'):
                    runner.verify_cost(bad, manifest, paired)
                for boundary in ('start_ns', 'end_ns'):
                    bad, edited_pair = deepcopy(receipt), deepcopy(paired)
                    # Move start inside entry binding, or end into saved checking.
                    bad['main_interval'][boundary] = (0 if boundary == 'start_ns'
                                                     else bad['ledger']['wall_ns'])
                    span = bad['main_interval']
                    edited_pair['execution']['wall_seconds'] = (span['end_ns'] - span['start_ns']) / 1e9
                    with self.subTest(boundary=boundary), \
                         self.assertRaisesRegex(AssertionError, 'boundary'):
                        runner.verify_cost(bad, manifest, edited_pair)

    def test_saved_check_rejects_reference_and_nested_output_changes(self):
        """Fresh outer hashes cannot bypass the full saved trace comparison."""
        parent = self.parent_manifest()
        with TemporaryDirectory() as folder:
            root = Path(folder)
            with self.file_patches(root, parent):
                mp, report = self.prepare_files(root, parent)
                runner.execute(mp, report)
                original = runner.read_report(report)
                bad = deepcopy(original)
                bad['outputs']['paired_report']['sha256'] = 'changed'
                path = root / 'bad-reference.json'
                runner.write_atomic(path, bad)
                with self.forbid_algorithms(), self.assertRaisesRegex(AssertionError, 'byte hash'):
                    runner.check(mp, path, root / 'bad-reference-check.json')

                # Build fresh altered artifacts, preserving all old evidence files.
                paired = runner.bound_reference(original['outputs']['paired_report'])
                shard = runner.bound_reference(paired['checkpoints'][0])
                shard['result']['runs'][0]['result']['run']['phases'][0]['kind'] = 'tampered'
                shard_path = root / 'bad-shard.json.gz'
                runner.write_atomic(shard_path, shard)
                paired['checkpoints'][0] = runner.reference(shard_path)
                paired_path = root / 'bad-paired.json.gz'
                runner.write_atomic(paired_path, paired)
                saved = runner.bound_reference(original['outputs']['saved_check'])
                saved['report_sha256'] = runner.checksum(paired_path)
                saved_path = root / 'bad-saved-check.json'
                runner.write_atomic(saved_path, saved)
                bad = deepcopy(original)
                bad['outputs'] = {'paired_report': runner.reference(paired_path),
                                  'saved_check': runner.reference(saved_path)}
                receipt_path = root / 'bad-nested-receipt.json'
                runner.write_atomic(receipt_path, bad)
                with self.forbid_algorithms(), self.assertRaisesRegex(AssertionError, 'full producer equality'):
                    runner.check(mp, receipt_path, root / 'bad-nested-check.json')
                self.assertFalse((root / 'bad-nested-check.json').exists())

    def test_existing_output_or_sibling_is_never_overwritten(self):
        """Each derived publication path must be unused before entry binding."""
        with TemporaryDirectory() as folder:
            root = Path(folder)
            for number, kind in enumerate(('receipt', 'paired', 'saved', 'directory')):
                output = root / f'cost-{number}.json.gz'
                paired, saved, directory = runner.output_paths(output)
                occupied = {'receipt': output, 'paired': paired, 'saved': saved, 'directory': directory}[kind]
                if kind == 'directory':
                    occupied.mkdir()
                    marker = occupied / 'keep.txt'
                    marker.write_bytes(b'original')
                else:
                    marker = occupied
                    marker.write_bytes(b'original')
                with patch.object(runner, 'bound_manifest', side_effect=AssertionError('must not bind')), \
                     self.assertRaisesRegex(AssertionError, 'fresh output paths'):
                    runner.execute(root / 'unused.json', output)
                self.assertEqual(marker.read_bytes(), b'original')

    def test_failure_retains_partial_shards_and_failed_phase_without_success(self):
        """An online rule mismatch leaves drawing evidence and an explicit failure."""
        parent = self.parent_manifest()
        with TemporaryDirectory() as folder:
            root = Path(folder)
            with self.file_patches(root, parent):
                mp, report = self.prepare_files(root, parent)
                with patch.object(owned, 'verify_rules', side_effect=AssertionError('synthetic rule mismatch')), \
                     self.assertRaisesRegex(AssertionError, 'synthetic rule mismatch'):
                    runner.execute(mp, report)
                paired, saved, directory = runner.output_paths(report)
                self.assertFalse(any(path.exists() for path in (report, paired, saved)))
                self.assertTrue((directory / '000-fixture.json.gz').exists())
                failures = list(directory.glob('failure-*.json.gz'))
                self.assertEqual(len(failures), 1)
                failure = runner.read_report(failures[0])
                self.assertIs(failure['complete'], False)
                ledger = verify(failure['context']['ledger'])
                self.assertEqual(ledger['stages']['online_rule_verify']['failed'], 1)
                before = {p.name: p.read_bytes() for p in directory.iterdir()}
                with self.assertRaisesRegex(AssertionError, 'fresh output paths'):
                    runner.execute(mp, report)
                self.assertEqual(before, {p.name: p.read_bytes() for p in directory.iterdir()})

    def test_entry_interruption_retains_failed_phase_and_manifest_bytes_binding(self):
        """An interrupted entry check is evidence of incompletion, never success."""
        with TemporaryDirectory() as folder:
            root = Path(folder)
            mp, report = root / 'manifest.json', root / 'interrupted.json.gz'
            runner.write_atomic(mp, {'synthetic': True})
            with patch.object(runner, 'bound_manifest', side_effect=KeyboardInterrupt()), \
                 self.assertRaises(KeyboardInterrupt):
                runner.execute(mp, report)
            paired, saved, directory = runner.output_paths(report)
            self.assertFalse(any(path.exists() for path in (report, paired, saved)))
            failures = list(directory.glob('failure-*.json.gz'))
            self.assertEqual(len(failures), 1)
            failure = runner.read_report(failures[0])
            self.assertIs(failure['complete'], False)
            self.assertEqual(failure['manifest_sha256'], runner.checksum(mp))
            ledger = verify(failure['context']['ledger'])
            self.assertEqual(set(ledger['stages']), {'entry_binding'})
            self.assertEqual(ledger['stages']['entry_binding']['failed'], 1)

    def test_check_output_and_evidence_output_are_exclusive(self):
        """Existing check receipts survive even before manifests are inspected."""
        with TemporaryDirectory() as folder:
            root = Path(folder)
            path = root / 'checked.json'
            path.write_bytes(b'preserve')
            with patch.object(runner, 'bound_manifest', side_effect=AssertionError('must not bind')), \
                 self.assertRaisesRegex(AssertionError, 'cost check exists'):
                runner.check(root / 'missing-manifest.json', root / 'missing-report.json', path)
            self.assertEqual(path.read_bytes(), b'preserve')
            evidence = root / 'fresh-evidence.json'
            evidence.write_bytes(b'preserve evidence')
            with patch.object(runner, 'bound_manifest', side_effect=AssertionError('must not bind')), \
                 self.assertRaisesRegex(AssertionError, 'evidence check exists'):
                runner.check(root / 'missing.json', root / 'missing-report.json', root / 'fresh.json')
            self.assertEqual(evidence.read_bytes(), b'preserve evidence')


if __name__ == '__main__':
    unittest.main()
