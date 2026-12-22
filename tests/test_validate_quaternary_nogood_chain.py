"""Test bounded continuation auditing without expanding the formal real input census.

Tiny abstract contacts exercise prefix/query/barrier contracts. The joined-K4
rejection control is not claimed to have a plane-map geometric realization.
"""

from contextlib import ExitStack, redirect_stdout
from copy import deepcopy
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import quaternary_history_nogoods as history
from scripts import quaternary_nogood_step as step
from scripts import validate_quaternary_nogood_chain as runner
from scripts.quaternary_triangle_saturation_low_color import solve_triangle_saturation
from tests.test_audit_quaternary_triangle_saturation import raw_saturation_trial_document

TEMP_ROOT = Path(__file__).resolve().parents[1] / 'outputs'


def fixture(raw=None, prefix=0):
    """Produce a complete development seed, distinct from the frozen real-geometry inputs."""
    raw = raw or {'sides': ['A', 'B', 'C', 'D'], 'lines': [
        {'id': str(i), 'left': a, 'right': b, 'kind': 'separator'}
        for i, (a, b) in enumerate((('A', 'B'), ('B', 'C'), ('C', 'D')))]}
    full = solve_triangle_saturation(raw)
    case = {'raw': raw, 'envelope': full, 'geometry': None, 'adapted': None}
    scope = history.make_history_scope(raw, full, prefix)
    parent = history.propagate_history_nogoods(history.prepare_history_base(scope), [])
    seed = step.take_low_color_step(parent)
    source = {'source': {'record_index': 0, 'run_index': 0, 'event_count': prefix,
                         'total_events': len(full['run']['events'])}}
    initial_status = parent['status'] if seed['kind'] == 'terminal' else seed['after']['status']
    row = {'id': 'unit-prefix%d' % prefix, 'parent_index': 0, 'source': source,
           'parent_shard': {'path': 'parent-shard.json', 'sha256': '0' * 64},
           'seed_step_sha256': runner.digest(seed), 'start_status': initial_status}
    return row, case, seed


class NogoodChainRunnerTests(unittest.TestCase):
    """Exercise real proof replay, raw oracle separation and adversarial saved evidence."""

    @classmethod
    def setUpClass(cls):
        """Build a small complete continuation once, before its saved-only audits."""
        cls.row, cls.case, cls.seed = fixture()
        cls.saved = runner.structural_scope(cls.row, cls.case, cls.seed)
        cls.offline = runner.offline_audit(cls.row, cls.case, cls.seed, cls.saved)

    def forbid_producers(self, include_solver=True):
        """Disallow all new/old production and exact-search aliases during saved checks."""
        stack = ExitStack()
        for name in ('continue_low_color_chain', '_stage', 'propagate_owned_contacts', 'close_matrix'):
            stack.enter_context(patch.object(runner.core, name, side_effect=AssertionError('chain producer rerun')))
        for name in ('take_low_color_step', 'propagate_owned_contacts', 'close_matrix'):
            stack.enter_context(patch.object(step, name, side_effect=AssertionError('seed producer rerun')))
        for name in ('prepare_history_base', 'probe_history_pair', 'propagate_history_nogoods'):
            stack.enter_context(patch.object(history, name, side_effect=AssertionError('history producer rerun')))
        if include_solver:
            stack.enter_context(patch.object(runner, 'solve_exact', side_effect=AssertionError('exact search rerun')))
            stack.enter_context(patch('scripts.exact_extendibility_oracle.solve_exact', side_effect=AssertionError('exact module rerun')))
        return stack

    def isolated_files(self, root, rows, cases, seeds):
        """Keep actual exclusive output files while isolating the large frozen ancestry."""
        stack = ExitStack()
        stack.enter_context(patch.object(runner, 'ROOT', root))
        stack.enter_context(patch.object(runner, 'sources', return_value={}))
        stack.enter_context(patch.object(runner, 'census', side_effect=lambda: {'scopes': deepcopy(rows)}))
        stack.enter_context(patch.object(runner, 'source_case',
            side_effect=lambda population, row, cache=None: deepcopy(cases[row['id']])))
        stack.enter_context(patch.object(runner, 'parent_seed', side_effect=lambda row: deepcopy(seeds[row['id']])))
        stack.enter_context(redirect_stdout(StringIO()))
        return stack

    def test_continues_actual_seed_after_and_completes_new_events(self):
        """The reused first commitment is counted apart from the new continuation."""
        chain = self.saved['chain']
        self.assertEqual(chain['initial_state']['commitments'], {'A': 1})
        self.assertEqual(chain['initial_state']['relations'], self.seed['after']['closure']['relations'])
        self.assertEqual(len(chain['events']), 3)
        self.assertEqual(chain['final_state']['status'], 'solved')
        summary = self.offline['summary']
        self.assertEqual((summary['new_events'], summary['new_commits'], summary['reused_seed_commits']), (3, 3, 1))
        self.assertTrue(summary['new_completed_continuation'])
        self.assertTrue(summary['prefix_audit_passed'])
        self.assertTrue(summary['passed'])
        self.assertEqual(summary['actual_prefix_obligations'], 7)
        self.assertIsNone(summary['first_lost_extendibility'])

    def test_saved_check_has_no_production_or_new_exact_search(self):
        """Stored seed/chain/exact certificates alone establish this finite audit."""
        with self.forbid_producers():
            checked = runner.offline_audit(self.row, self.case, self.seed, self.saved, deepcopy(self.offline))
        self.assertEqual(checked, self.offline)

    def test_terminal_seed_does_not_become_a_new_completed_continuation(self):
        """An inherited solved observation produces zero new events."""
        row, case, seed = fixture(prefix=4)
        saved = runner.structural_scope(row, case, seed)
        evidence = runner.offline_audit(row, case, seed, saved)
        self.assertEqual(saved['chain']['events'], [])
        summary = evidence['summary']
        self.assertTrue(summary['old_terminal_start'])
        self.assertFalse(summary['new_completed_continuation'])
        self.assertEqual((summary['new_commits'], summary['oracle_queries']), (0, 1))
        self.assertTrue(summary['passed'])

    def test_step_limit_keeps_prefix_safety_separate_from_completion(self):
        """Safe but unfinished bounded continuations are never counted as complete success."""
        with patch.dict(runner.RESOURCES, {'step_limit': 1}):
            saved = runner.structural_scope(self.row, self.case, self.seed)
            audit = runner.offline_audit(self.row, self.case, self.seed, saved)
            with self.forbid_producers():
                runner.offline_audit(self.row, self.case, self.seed, saved, audit)
        summary = audit['summary']
        self.assertEqual(summary['stop_reason'], 'step-limit-exhausted')
        self.assertTrue(summary['prefix_audit_passed'])
        self.assertFalse(summary['completed'])
        self.assertFalse(summary['passed'])
        self.assertEqual(summary['final_status'], 'underdetermined')

    def test_unknown_is_saved_unpassed_without_witness_exception(self):
        """A valid UNKNOWN schema remains unresolved, not a negative or pass."""
        with patch.dict(runner.RESOURCES, {'oracle_node_limit': 0}):
            evidence = runner.offline_audit(self.row, self.case, self.seed, self.saved)
            with self.forbid_producers():
                checked = runner.offline_audit(self.row, self.case, self.seed, self.saved, evidence)
        self.assertFalse(checked['summary']['passed'])
        self.assertFalse(checked['summary']['prefix_audit_passed'])
        self.assertTrue(checked['summary']['completed'])
        self.assertEqual(checked['summary']['initial_exact_status'], 'unknown')
        self.assertTrue(all(w['retained'] is None for w in checked['witnesses']))
        self.assertGreater(checked['summary']['unknown_obligations'], 0)

    def test_rejection_in_chain_has_raw_unsat_and_retains_commitments(self):
        """An isolated first side shifts the abstract rejection into the new chain."""
        raw = raw_saturation_trial_document()
        raw['sides'].insert(0, 'K')
        row, case, seed = fixture(raw=raw)
        self.assertEqual(seed['literal'], ['K', 1])
        saved = runner.structural_scope(row, case, seed)
        audit = runner.offline_audit(row, case, seed, saved)
        first = saved['chain']['events'][0]
        self.assertEqual((first['kind'], first['literal']), ('reject', ['P', 1]))
        self.assertEqual(first['commitments_before'], first['commitments_after'])
        self.assertEqual(audit['steps'][0]['rejection_status'], 'unsat')
        self.assertEqual(audit['steps'][0]['before_oracle_index'], audit['steps'][0]['after_oracle_index'])
        self.assertTrue(audit['summary']['passed'])
        self.assertEqual(audit['summary']['new_rejections'], 1)

    def test_every_actual_prefix_uses_original_raw_premises(self):
        """Exact anchors contain cumulative actual commits, never derived states/EQ/NEQ."""
        for index, phase, state in runner.actual_prefixes(self.saved['chain']):
            item = next(o for o in self.offline['obligations'] if o['kind'] == 'extendibility'
                        and o['event_index'] == index and o['phase'] == phase)
            anchors = self.offline['oracle_records'][item['oracle_index']]['anchors']
            _, _, expected = runner.previous.raw_problem(self.case, state['commitments'])
            self.assertEqual(anchors, [[i, color] for i, color in sorted(expected.items())])

    def test_scope_query_dedup_preserves_all_repeated_phase_obligations(self):
        """The previous after and next before refer to one exact query but both remain audited."""
        records = self.offline['oracle_records']
        self.assertEqual(len(records), len({runner.canonical(record['anchors']) for record in records}))
        for first, second in zip(self.offline['steps'], self.offline['steps'][1:]):
            self.assertEqual(first['after_oracle_index'], second['before_oracle_index'])
        self.assertGreater(self.offline['summary']['obligations'], len(records))

    def test_deletion_baseline_is_the_immediate_before_not_recomputed_structure(self):
        """A mechanical spy records exact baseline/final objects without changing the inventory."""
        calls, original = [], runner.previous.matrix_deletions
        def record(names, baseline, final, fixed):
            """Record copied arguments and then compute the real deletion list."""
            calls.append((deepcopy(baseline), deepcopy(final)))
            return original(names, baseline, final, fixed)
        with patch.object(runner.previous, 'matrix_deletions', side_effect=record):
            runner.requested_queries(self.case, self.saved['chain'])
        chain = self.saved['chain']
        self.assertEqual(calls[0][0], chain['seed_step']['parent']['base']['outcome']['relations'])
        before = chain['initial_state']['relations']
        for number, event in enumerate(chain['events']):
            self.assertEqual(calls[1 + 2 * number][0], before)
            self.assertEqual(calls[2 + 2 * number][0], before)
            before = event['after']['closure']['relations']

    def test_changed_history_or_seed_or_intermediate_event_is_rejected(self):
        """A later valid-looking final state cannot hide a changed earlier prefix."""
        for kind in ('source', 'seed', 'initial', 'event', 'final', 'identity'):
            case, seed, saved = deepcopy(self.case), deepcopy(self.seed), deepcopy(self.saved)
            if kind == 'source':
                case['raw']['lines'][0]['id'] = 'changed'
            elif kind == 'seed':
                seed['commitments_after'] = {}
            elif kind == 'initial':
                saved['chain']['initial_state']['commitments'] = {}
            elif kind == 'event':
                saved['chain']['events'][1]['commitments_before'] = {}
            elif kind == 'final':
                saved['chain']['final_state']['status'] = 'underdetermined'
            else:
                saved['input_sha256'] = 'f' * 64
            with self.subTest(kind=kind), self.forbid_producers(), self.assertRaises(AssertionError):
                runner.offline_audit(self.row, case, seed, saved, self.offline)

    def test_exact_evidence_steps_or_summary_tampering_is_rejected(self):
        """Saved witness/query/step coverage and all counts are independently reconstructed."""
        for kind in ('witness', 'query', 'obligation', 'steps', 'witnesses', 'summary'):
            evidence = deepcopy(self.offline)
            if kind == 'witness':
                evidence['oracle_records'][0]['result']['witness'] = [1, 1, 1, 1]
            elif kind == 'query':
                evidence['oracle_records'].pop()
            elif kind == 'obligation':
                evidence['obligations'].clear()
            elif kind == 'steps':
                evidence['steps'][0]['lost_extendibility'] = True
            elif kind == 'witnesses':
                evidence['witnesses'].pop()
            else:
                evidence['summary']['new_commits'] += 1
            with self.subTest(kind=kind), self.forbid_producers(), self.assertRaises((AssertionError, ValueError)):
                runner.offline_audit(self.row, self.case, self.seed, self.saved, evidence)

    def test_no_extra_joint_information_is_not_called_new_coloring_power(self):
        """Ordinary commitment propagation is separate from joint-matrix differences."""
        self.assertTrue(all(row['unary'] == row['binary'] == 0 for row in self.offline['summary']['joint_information']))
        summary = runner.summarize([self.offline])
        self.assertEqual(summary['new_completed_continuations'], 1)
        self.assertEqual(summary['old_terminal_starts'], 0)
        self.assertEqual(summary['reused_seed_commits'], 1)

    def test_all_chains_persist_before_the_first_exact_query(self):
        """The first oracle sees all declared new chains and the complete saved index."""
        terminal_row, terminal_case, terminal_seed = fixture(prefix=4)
        rows = [self.row, terminal_row]
        cases = {self.row['id']: self.case, terminal_row['id']: terminal_case}
        seeds = {self.row['id']: self.seed, terminal_row['id']: terminal_seed}
        with TemporaryDirectory(dir=TEMP_ROOT) as directory:
            root = Path(directory)
            with self.isolated_files(root, rows, cases, seeds):
                manifest, report, checked = root / 'manifest.json', root / 'run.json', root / 'check.json'
                with self.forbid_producers():
                    runner.prepare(manifest)
                original, called = runner.solve_exact, []
                def guarded(*args, **kwargs):
                    """Check the physical barrier file before delegating to exact search."""
                    index = runner.read_report(root / 'run.json.producer.json.gz')
                    self.assertEqual((index['status'], index['scopes']), ('complete', 2))
                    self.assertEqual(len(index['checkpoints']), 2)
                    self.assertEqual(index['oracle_calls_before_checkpoint'], 0)
                    called.append(True)
                    return original(*args, **kwargs)
                with patch.object(runner, 'solve_exact', side_effect=guarded):
                    summary = runner.execute(manifest, report)
                self.assertTrue(summary['passed'])
                self.assertTrue(called)
                self.assertEqual((summary['new_completed_continuations'], summary['old_terminal_starts']), (1, 1))
                with self.forbid_producers():
                    result = runner.check(manifest, report, checked)
                self.assertTrue(result['passed'])
                self.assertEqual((result['producer_reruns'], result['exact_solver_reruns']), (0, 0))
                with self.assertRaises(AssertionError):
                    runner.check(manifest, report, checked)

    def test_soft_limit_preserves_incomplete_run_without_exact_calls(self):
        """Soft interruption retains inspectable partial evidence rather than claiming completion."""
        with TemporaryDirectory(dir=TEMP_ROOT) as directory:
            root = Path(directory)
            with self.isolated_files(root, [self.row], {self.row['id']: self.case}, {self.row['id']: self.seed}), \
                    patch.dict(runner.RESOURCES, {'whole_soft_seconds': 0}), \
                    patch.object(runner, 'solve_exact', side_effect=AssertionError('unexpected oracle')):
                manifest, report = root / 'manifest.json', root / 'run.json'
                runner.prepare(manifest)
                with self.assertRaises(AssertionError):
                    runner.execute(manifest, report)
                incomplete = runner.read_report(report)
                self.assertEqual((incomplete['status'], incomplete['passed']), ('incomplete', False))
                self.assertEqual(incomplete['completed_producer_scopes'], 0)

    def test_reference_bytes_changed_is_rejected(self):
        """Every referenced artifact is checked as actual bytes, not a trusted path label."""
        with TemporaryDirectory(dir=TEMP_ROOT) as directory, patch.object(runner, 'ROOT', Path(directory)):
            path = Path(directory) / 'value.json'
            runner.write_new(path, {'old': True})
            ref = runner.reference(path)
            path.write_text('{"new":true}', encoding='utf-8')
            with self.assertRaises(AssertionError):
                runner.bound_reference(ref)


if __name__ == '__main__':
    unittest.main()
