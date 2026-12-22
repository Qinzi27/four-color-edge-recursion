"""Exercise producer/oracle separation and strict saved history-run auditing.

Small synthetic raw contact cases test the runner contract only. They do not
replace, expand, or filter the declared real archived geometry census.
"""

from contextlib import ExitStack, redirect_stdout
from copy import deepcopy
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import validate_quaternary_history_nogoods as runner
from scripts.quaternary_triangle_saturation_low_color import solve_triangle_saturation

TEST_TEMP_ROOT = Path(__file__).resolve().parents[1] / 'outputs'


def fixture(prefix=0):
    """Keep source identities distinct from the two selected literal colors."""
    raw = {'sides': ['A', 'B'], 'lines': [
        {'id': 'physical', 'left': 'A', 'right': 'B', 'kind': 'separator'}]}
    envelope = solve_triangle_saturation(raw)
    row = {'id': 'unit-prefix%d' % prefix, 'record_index': 0, 'run_index': 0,
           'event_count': prefix, 'total_events': len(envelope['run']['events']), 'vertices': 2}
    case = {'raw': raw, 'envelope': envelope, 'geometry': None, 'adapted': None}
    return row, case


def population(rows):
    """Supply isolated unit metadata without touching the archived experiment."""
    return {'selected_indices': [0], 'scopes': rows, 'inspected': [{'index': 0}], 'uninspected_indices': []}


class HistoryNogoodRunnerTests(unittest.TestCase):
    """Check public experiment behavior and adversarial saved evidence."""

    @classmethod
    def setUpClass(cls):
        """Produce complete tiny evidence before independent offline checking."""
        cls.row, cls.case = fixture()
        cls.saved = runner.structural_scope(cls.row, cls.case)
        cls.offline = runner.offline_audit(cls.row, cls.case, cls.saved)

    def forbid_producers(self, include_solver=True):
        """Saved audit may call checkers, but no routine that generates answers."""
        stack = ExitStack()
        for name in ('prepare_history_base', 'history_candidate_pairs', 'probe_history_pair',
                     'propagate_history_nogoods', 'propagate_owned_contacts', 'close_matrix'):
            stack.enter_context(patch.object(runner.core, name, side_effect=AssertionError('producer rerun')))
        if include_solver:
            stack.enter_context(patch.object(runner, 'solve_exact', side_effect=AssertionError('oracle rerun')))
            stack.enter_context(patch('scripts.exact_extendibility_oracle.solve_exact',
                                     side_effect=AssertionError('oracle module rerun')))
        return stack

    def isolated_files(self, root, rows, cases):
        """Use real exclusive files/hashes while isolating ancestry and census."""
        stack = ExitStack()
        stack.enter_context(patch.object(runner, 'ROOT', root))
        stack.enter_context(patch.object(runner, 'PARENT', 'parent.json'))
        stack.enter_context(patch.object(runner, 'sources', return_value={}))
        stack.enter_context(patch.object(runner, 'census', return_value=population(deepcopy(rows))))
        stack.enter_context(patch.object(runner, 'source_case', side_effect=lambda row: deepcopy(cases[row['id']])) )
        stack.enter_context(redirect_stdout(StringIO()))
        runner.write_new(root / 'parent.json', {'unit_fixture': True})
        return stack

    def test_current_low_color_pair_order_and_terminal_empty(self):
        """Targets arise from the current matrix and scheduled color priority."""
        selection = self.saved['selection']
        self.assertEqual(selection['next_side'], 'A')
        self.assertEqual(selection['pairs'], [[['A', a], ['B', b]]
                         for a in range(1, 5) for b in range(1, 5) if a != b])
        self.assertEqual((selection['available_pairs'], selection['truncated']), (12, False))
        row, case = fixture(2)
        terminal = runner.structural_scope(row, case)
        self.assertEqual(terminal['selection']['pairs'], [])
        self.assertEqual(terminal['closure']['status'], 'solved')

    def test_saved_check_replays_certificates_without_solver_or_producer(self):
        """A stored complete SAT witness supports the base, not a safety label."""
        with self.forbid_producers():
            checked = runner.offline_audit(self.row, self.case, self.saved, deepcopy(self.offline))
        self.assertTrue(checked['summary']['passed'])
        self.assertEqual(checked['summary']['base_status'], 'sat')
        self.assertEqual(checked['summary']['new_binary_deletions'], 0)
        self.assertEqual(checked['summary']['unsound_deletion_obligations'], 0)
        self.assertIs(checked['summary']['base_witness_retained'], True)
        self.assertEqual(checked['summary']['continuation']['kind'], 'commit')
        self.assertEqual(runner.summarize([checked])['production_color_commits'], 0)

    def test_future_literal_is_not_a_target_input(self):
        """Changing a future archived action does not change the selector output."""
        original = deepcopy(self.saved['base'])
        before = runner.select_pairs(original)
        # The selector never reads events, so a changed provenance-only field
        # leaves targets unchanged; full evidence checking would still reject it.
        original['scope']['source_envelope_sha256'] = 'f' * 64
        self.assertEqual(runner.select_pairs(original), before)

    def test_cap_is_explicit_and_selected_side_may_be_second_endpoint(self):
        """Sorting is low color first even when canonical pair order is reversed."""
        base = deepcopy(self.saved['base'])
        with patch.object(runner, '_selection', return_value=(1, {'side': 1})), \
                patch.dict(runner.RESOURCES, {'max_pairs_per_scope': 3}):
            selected = runner.select_pairs(base)
        self.assertEqual(selected['pairs'], [[['A', a], ['B', 1]] for a in (2, 3, 4)])
        self.assertTrue(selected['truncated'])
        self.assertEqual(selected['available_pairs'], 12)

    def test_missing_targets_or_refutations_are_rejected(self):
        """Coverage includes inconclusive pairs and their exact ordering."""
        for kind in ('drop', 'swap', 'status', 'base', 'closure'):
            saved = deepcopy(self.saved)
            if kind == 'drop':
                saved['probes'].pop()
            elif kind == 'swap':
                saved['probes'][0], saved['probes'][1] = saved['probes'][1], saved['probes'][0]
            elif kind == 'status':
                saved['probes'][0]['status'] = 'learned'
            elif kind == 'base':
                saved['base']['scope']['commitments'] = {'A': 1}
            else:
                saved['closure']['domains'][0] = [1]
            with self.subTest(kind=kind), self.forbid_producers(), self.assertRaises(AssertionError):
                runner.offline_audit(self.row, self.case, saved, self.offline)

    def test_tampered_witness_summary_or_coverage_is_rejected(self):
        """Saved evidence must establish its claim directly from original edges."""
        for kind in ('witness', 'summary', 'query', 'obligation'):
            evidence = deepcopy(self.offline)
            if kind == 'witness':
                evidence['oracle_records'][0]['result']['witness'] = [1, 1]
            elif kind == 'summary':
                evidence['summary']['learned'] = 1
            elif kind == 'query':
                evidence['oracle_records'].clear()
            else:
                evidence['obligations'].clear()
            with self.subTest(kind=kind), self.forbid_producers(), self.assertRaises((AssertionError, ValueError)):
                runner.offline_audit(self.row, self.case, self.saved, evidence)

    def test_unknown_remains_unpassed_and_never_unsat(self):
        """A zero-node post-run query is unresolved even with valid schema."""
        with patch.dict(runner.RESOURCES, {'oracle_node_limit': 0}):
            evidence = runner.offline_audit(self.row, self.case, self.saved)
            with self.forbid_producers():
                checked = runner.offline_audit(self.row, self.case, self.saved, evidence)
        self.assertFalse(checked['summary']['passed'])
        self.assertEqual(checked['summary']['base_status'], 'unknown')
        self.assertEqual(checked['summary']['unknown_obligations'], 1)
        self.assertEqual(checked['summary']['verified_unsat_deletions'], 0)

    def test_deletion_inventory_includes_unary_and_all_cascade_pairs(self):
        """Every removed literal pair gets a raw-edge obligation, not only seeds."""
        saved = deepcopy(self.saved)
        saved['closure']['domains'][0] = [2, 3, 4]
        saved['closure']['closure']['relations'][0][1] &= ~(1 << 1)
        saved['closure']['closure']['relations'][1][0] &= ~(1 << 4)
        obligations = runner.deletion_obligations(saved)
        self.assertEqual(obligations, [{'kind': 'base', 'literals': []},
                         {'kind': 'unary', 'literals': [['A', 1]]},
                         {'kind': 'pair', 'literals': [['A', 1], ['B', 2]]}])

    def test_raw_problem_ignores_bridge_and_point_contacts(self):
        """Only physical separators create independent inequality constraints."""
        case = deepcopy(self.case)
        case['raw']['lines'].append({'id': 'dangling', 'left': 'A', 'right': 'A', 'kind': 'bridge'})
        case['raw']['point_contacts'] = [{'sides': ['A', 'B']}]
        self.assertEqual(runner.raw_problem(case, self.saved), (['A', 'B'], [(0, 1)], {}))
        case['raw']['states'] = {'A': '0111'}
        with self.assertRaises(AssertionError):
            runner.raw_problem(case, self.saved)

    def test_full_pipeline_freezes_then_saves_all_producers_before_oracle(self):
        """The first exact call sees a complete persisted producer index."""
        rows, cases = [self.row], {self.row['id']: self.case}
        with TemporaryDirectory(dir=TEST_TEMP_ROOT) as directory:
            root = Path(directory)
            with self.isolated_files(root, rows, cases):
                manifest, report, checked = root / 'manifest.json', root / 'run.json', root / 'check.json'
                with self.forbid_producers():
                    runner.prepare(manifest)
                calls, original = [], runner.solve_exact
                def guarded_oracle(*args, **kwargs):
                    """Assert the phase barrier before delegating to the real solver."""
                    barrier = runner.read_report(root / 'run.json.producer.json.gz')
                    self.assertEqual(barrier['status'], 'complete')
                    self.assertEqual(barrier['scopes'], len(rows))
                    self.assertEqual(len(barrier['checkpoints']), len(rows))
                    self.assertEqual(barrier['oracle_calls_before_checkpoint'], 0)
                    calls.append(True)
                    return original(*args, **kwargs)
                with patch.object(runner, 'solve_exact', side_effect=guarded_oracle):
                    summary = runner.execute(manifest, report)
                self.assertTrue(summary['passed'])
                self.assertEqual(len(calls), 1)
                with self.forbid_producers():
                    result = runner.check(manifest, report, checked)
                self.assertTrue(result['passed'])
                self.assertEqual((result['producer_reruns'], result['exact_solver_reruns']), (0, 0))
                with self.assertRaises(AssertionError):
                    runner.check(manifest, report, checked)

    def test_soft_limit_preserves_incomplete_status_without_oracle(self):
        """Resource exhaustion writes inspectable failure, not UNSAT or success."""
        with TemporaryDirectory(dir=TEST_TEMP_ROOT) as directory:
            root = Path(directory)
            with self.isolated_files(root, [self.row], {self.row['id']: self.case}), \
                    patch.dict(runner.RESOURCES, {'whole_soft_seconds': 0}), \
                    patch.object(runner, 'solve_exact', side_effect=AssertionError('unexpected oracle')):
                manifest, report = root / 'manifest.json', root / 'run.json'
                runner.prepare(manifest)
                with self.assertRaises(AssertionError):
                    runner.execute(manifest, report)
                result = runner.read_report(report)
                self.assertEqual((result['status'], result['passed']), ('incomplete', False))
                self.assertEqual(result['completed_producer_scopes'], 0)

    def test_changed_saved_checkpoint_bytes_are_rejected(self):
        """A checkpoint reference binds actual bytes before JSON is trusted."""
        with TemporaryDirectory(dir=TEST_TEMP_ROOT) as directory, patch.object(runner, 'ROOT', Path(directory)):
            path = Path(directory) / 'evidence.json'
            runner.write_new(path, {'original': True})
            ref = runner.reference(path)
            path.write_text('{"changed":true}', encoding='utf-8')
            with self.assertRaises(AssertionError):
                runner.bound_reference(ref)


if __name__ == '__main__':
    unittest.main()
