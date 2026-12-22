"""Exercise fresh raw-start auditing on tiny controls, not the formal 84 drawings.

Abstract fixtures isolate initialization, prefix, deduplication and persistence
contracts. Synthetic evidence attacks are not asserted mathematical failures.
"""

from contextlib import ExitStack, redirect_stdout
from copy import deepcopy
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import validate_quaternary_nogood_fresh as runner
from scripts import quaternary_history_nogoods as history
from scripts import quaternary_nogood_step as step
from scripts import quaternary_nogood_chain as chain

TEMP_ROOT = Path(__file__).resolve().parents[1] / 'outputs'


def fixture(raw=None, name='unit'):
    """Use an abstract anchored edge plus an isolated side, not a claimed plane drawing."""
    raw = raw if raw is not None else {'sides': ['A', 'B', 'C'], 'anchors': {'A': 1},
          'lines': [{'id': 'ab', 'left': 'A', 'right': 'B', 'kind': 'separator'}]}
    return {'id': name, 'status': 'ready', 'reason': None, 'raw': raw, 'geometry': None, 'adapted': None}


class FreshNogoodRunnerTests(unittest.TestCase):
    """Reconstruct all raw queries and saved evidence while explicitly forbidding reruns."""

    @classmethod
    def setUpClass(cls):
        """Produce one small complete fixture once, with no formal geometry experiment."""
        cls.row = fixture()
        cls.saved = runner.structural_case(cls.row)
        cls.offline = runner.offline_audit(cls.row, cls.saved)

    def forbid_producers(self, solver=True):
        """Forbid both wrapper and nested producer/search aliases during saved replay."""
        stack = ExitStack()
        for name in ('solve_fresh_nogood', 'solve_triangle_saturation', 'take_low_color_step', 'continue_low_color_chain'):
            stack.enter_context(patch.object(runner.core, name, side_effect=AssertionError('fresh producer rerun')))
        for name in ('prepare_history_base', 'probe_history_pair', 'propagate_history_nogoods'):
            stack.enter_context(patch.object(history, name, side_effect=AssertionError('history producer rerun')))
        stack.enter_context(patch.object(step, 'take_low_color_step', side_effect=AssertionError('first step rerun')))
        stack.enter_context(patch.object(chain, 'continue_low_color_chain', side_effect=AssertionError('chain rerun')))
        if solver:
            stack.enter_context(patch.object(runner, 'solve_exact', side_effect=AssertionError('oracle search rerun')))
            stack.enter_context(patch('scripts.exact_extendibility_oracle.solve_exact', side_effect=AssertionError('exact module rerun')))
        return stack

    def isolated_files(self, root, rows):
        """Keep real exclusive files and barriers while replacing only formal census ancestry."""
        population = {'inventory': {'records': [], 'histories': []}, 'overlap': {}, 'cases': deepcopy(rows)}
        stack = ExitStack()
        stack.enter_context(patch.object(runner, 'ROOT', root))
        stack.enter_context(patch.object(runner, 'sources', return_value={}))
        stack.enter_context(patch.object(runner, 'population', return_value=population))
        stack.enter_context(patch.object(runner, 'verify_population', side_effect=lambda value: value))
        stack.enter_context(redirect_stdout(StringIO()))
        return stack

    def test_raw_matrix_has_only_physical_edges_and_explicit_anchors(self):
        """No arc propagation, point-contact exclusion, or bridge inequality enters the baseline."""
        raw = deepcopy(self.row['raw'])
        raw['lines'].append({'id': 'bridge', 'left': 'C', 'right': 'C', 'kind': 'bridge'})
        raw['point_contacts'] = [{'sides': ['B', 'C']}]
        with self.forbid_producers():
            matrix = runner.raw_initial_matrix(raw)
        self.assertEqual(matrix[0][0], 1)
        self.assertEqual(matrix[1][1], sum(1 << (5 * i) for i in range(4)))
        self.assertEqual(matrix[2][2], matrix[1][1])
        self.assertEqual(matrix[1][2], 65535)
        self.assertEqual(matrix[0][1], 14)
        self.assertEqual(matrix[0][2], 15)

    def test_initialization_deletions_are_checked_before_the_first_step(self):
        """B=1 was not removed from the direct diagonal but must be audited after propagation."""
        obligations = self.offline['obligations']
        item = next(o for o in obligations if o['namespace'] == 'initial' and o['kind'] == 'unary')
        self.assertEqual(item['literals'], [['B', 1]])
        record = self.offline['oracle_records'][item['oracle_index']]
        self.assertEqual(record['anchors'], [[0, 1], [1, 1]])
        self.assertEqual(record['result']['status'], 'unsat')
        self.assertEqual(self.offline['summary']['initial_deletion_obligations'], 5)
        self.assertEqual(self.offline['witnesses'][0]['namespace'], 'initial')
        self.assertTrue(self.offline['witnesses'][0]['retained'])

    def test_first_step_is_new_and_precedes_every_chain_event(self):
        """The fresh first commitment cannot disappear into a reused-seed statistic."""
        summary = self.offline['summary']
        self.assertEqual((summary['first_step_new_events'], summary['chain_new_events'], summary['new_events']), (1, 1, 2))
        self.assertEqual((summary['new_commits'], summary['new_rejections']), (2, 0))
        self.assertEqual([s['namespace'] for s in self.offline['steps']], ['first_step', 'chain'])
        self.assertEqual([s['step_index'] for s in self.offline['steps']], [0, 1])
        self.assertEqual(self.offline['steps'][0]['literal'], ['B', 2])
        self.assertEqual(self.offline['steps'][1]['literal'], ['C', 1])
        self.assertEqual(summary['actual_prefix_obligations'], 6)
        self.assertTrue(summary['passed'])
        self.assertIsNone(summary['first_lost_extendibility'])

    def test_global_query_dedup_preserves_namespace_and_local_indices(self):
        """Repeated actual premises share a query while each independent phase obligation remains."""
        records, obligations = self.offline['oracle_records'], self.offline['obligations']
        self.assertEqual(len(records), len({runner.canonical(r['anchors']) for r in records}))
        same_start = [o for o in obligations if o['kind'] == 'extendibility'
                      and (o['namespace'], o['phase']) in [('initial', 'initial'), ('first_step', 'before')]]
        self.assertEqual(len(same_start), 2)
        self.assertEqual(len({o['oracle_index'] for o in same_start}), 1)
        self.assertTrue(all(type(o['local_oracle_index']) is int for o in obligations))
        self.assertEqual(self.offline['steps'][0]['after_oracle_index'], self.offline['steps'][1]['before_oracle_index'])

    def test_every_actual_query_contains_only_raw_anchors_and_actual_commits(self):
        """Derived states, equalities, learned restrictions and trial assumptions stay outside E."""
        actual = [o for o in self.offline['obligations'] if o['kind'] == 'extendibility']
        for item in actual:
            if item['namespace'] == 'initial':
                commitments = {}
            elif item['namespace'] == 'first_step':
                commitments = self.saved['result']['first_step']['commitments_' + item['phase']]
            else:
                states = {(index, phase): state for index, phase, state in
                          runner.chain_audit.actual_prefixes(self.saved['result']['chain'])}
                commitments = states[item['event_index'], item['phase']]['commitments']
            _, _, fixed = runner.step_audit.raw_problem(self.row, commitments)
            self.assertEqual(self.offline['oracle_records'][item['oracle_index']]['anchors'],
                             [[i, color] for i, color in sorted(fixed.items())])
        contaminated = deepcopy(self.row)
        contaminated['raw']['states'] = {'B': '1110'}
        with self.assertRaises(AssertionError):
            runner.requested_queries(contaminated, self.saved['result'])

    def test_saved_evidence_replays_without_any_producer_or_oracle_search(self):
        """Stored full proof objects, exact witnesses and certificates suffice for replay."""
        with self.forbid_producers():
            checked = runner.offline_audit(self.row, self.saved, deepcopy(self.offline))
        self.assertEqual(checked, self.offline)

    def test_initial_conflict_is_retained_but_not_a_completed_coloring(self):
        """An abstract invalid initial anchoring is UNSAT, not algorithmic success."""
        row = fixture({'sides': ['A', 'B'], 'anchors': {'A': 1, 'B': 1},
                       'lines': [{'id': 'ab', 'left': 'A', 'right': 'B', 'kind': 'separator'}]})
        saved = runner.structural_case(row)
        self.assertEqual(saved['status'], 'complete')
        audit = runner.offline_audit(row, saved)
        with self.forbid_producers():
            runner.offline_audit(row, saved, audit)
        summary = audit['summary']
        self.assertEqual((summary['initial_status'], summary['initial_exact_status']), ('conflict', 'unsat'))
        self.assertEqual((summary['new_events'], summary['pair_probes']), (0, 0))
        self.assertFalse(summary['initial_unsound_conflict'])
        self.assertFalse(summary['completed'])
        self.assertFalse(summary['passed'])

    def test_terminal_initialization_has_zero_new_decisions(self):
        """A one-side anchored control finishes without inventing a first event."""
        row = fixture({'sides': ['A'], 'anchors': {'A': 1}, 'lines': []})
        audit = runner.offline_audit(row, runner.structural_case(row))
        summary = audit['summary']
        self.assertEqual((summary['first_step_kind'], summary['new_events'], summary['pair_probes']), ('terminal', 0, 0))
        self.assertEqual(summary['oracle_queries'], 1)
        self.assertTrue(summary['passed'])

    def test_unknown_is_saved_without_inventing_a_witness_or_success(self):
        """UNKNOWN remains unresolved even when the separate structural process says solved."""
        with patch.dict(runner.RESOURCES, {'oracle_node_limit': 0}):
            audit = runner.offline_audit(self.row, self.saved)
            with self.forbid_producers():
                runner.offline_audit(self.row, self.saved, audit)
        self.assertEqual(audit['summary']['initial_exact_status'], 'unknown')
        self.assertTrue(audit['summary']['completed'])
        self.assertFalse(audit['summary']['passed'])
        self.assertTrue(all(w['retained'] is None for w in audit['witnesses']))

    def test_zero_chain_budget_keeps_safe_prefix_and_incomplete_distinct(self):
        """The actual first event is still audited when no continuation event is allowed."""
        with patch.dict(runner.RESOURCES, {'step_limit': 0}):
            saved = runner.structural_case(self.row)
            audit = runner.offline_audit(self.row, saved)
            with self.forbid_producers():
                runner.offline_audit(self.row, saved, audit)
        summary = audit['summary']
        self.assertEqual((summary['new_events'], summary['chain_new_events'], summary['stop_reason']), (1, 0, 'step-limit-exhausted'))
        self.assertTrue(summary['prefix_audit_passed'])
        self.assertFalse(summary['completed'])
        self.assertFalse(summary['passed'])

    def test_geometry_error_is_preserved_and_never_calls_coloring_or_exact(self):
        """A failed geometry remains in the denominator with a concrete preparation reason."""
        record = {'id': 'broken', 'key': 'key', 'document': {}, 'expected_global_faces': 2}
        export = {'key': 'key', 'status': 'geometry_error', 'coloring_performed': False, 'errors': ['unit bad segment']}
        row = runner.prepared_case(record, export)
        self.assertEqual(row['status'], 'input_error')
        self.assertIn('unit bad segment', row['reason'])
        with self.forbid_producers():
            saved = runner.structural_case(row)
            audit = runner.offline_audit(row, saved)
            runner.offline_audit(row, saved, audit)
        self.assertEqual(audit['oracle_records'], [])
        self.assertFalse(audit['summary']['passed'])
        self.assertEqual(runner.summarize([audit])['input_errors'], 1)

    def test_producer_exception_is_retained_then_raw_initialization_is_still_audited(self):
        """An implementation failure cannot silently drop an input or assert its success."""
        with patch.object(runner.core, 'solve_fresh_nogood', side_effect=ValueError('synthetic development failure')):
            saved = runner.structural_case(self.row)
        self.assertEqual(saved['status'], 'producer_error')
        audit = runner.offline_audit(self.row, saved)
        self.assertEqual(audit['summary']['initial_exact_status'], 'sat')
        self.assertEqual(audit['summary']['new_events'], 0)
        self.assertFalse(audit['summary']['prefix_audit_passed'])
        self.assertEqual(runner.summarize([audit])['producer_errors'], 1)

    def test_saved_queries_prefixes_counts_and_witness_tampering_are_rejected(self):
        """Every saved accounting item is derived again from complete evidence."""
        for mutation in ('query', 'obligation', 'local_index', 'step', 'witness', 'summary', 'certificate'):
            changed = deepcopy(self.offline)
            if mutation == 'query':
                changed['oracle_records'][0]['anchors'] = []
            elif mutation == 'obligation':
                changed['obligations'].pop()
            elif mutation == 'local_index':
                changed['obligations'][0]['local_oracle_index'] = 999
            elif mutation == 'step':
                changed['steps'].reverse()
            elif mutation == 'witness':
                changed['witnesses'][0]['retained'] = False
            elif mutation == 'summary':
                changed['summary']['new_events'] -= 1
            else:
                changed['oracle_records'][0]['result']['witness'][1] = 1
            with self.subTest(mutation=mutation), self.forbid_producers(), self.assertRaises((AssertionError, ValueError)):
                runner.offline_audit(self.row, self.saved, changed)

    def test_changed_raw_or_initialization_or_first_step_is_rejected(self):
        """Complete body checking prevents a valid-looking final state from hiding earlier mutation."""
        for mutation in ('raw', 'initial', 'first', 'chain', 'identity'):
            row, saved = deepcopy(self.row), deepcopy(self.saved)
            if mutation == 'raw':
                row['raw']['lines'][0]['id'] = 'modified'
            elif mutation == 'initial':
                saved['result']['base']['scope']['prefix']['run']['decision_limit'] = 1
            elif mutation == 'first':
                saved['result']['first_step']['literal'][1] = 4
            elif mutation == 'chain':
                saved['result']['chain']['events'][0]['commitments_before'] = {}
            else:
                saved['input_sha256'] = '0' * 64
            with self.subTest(mutation=mutation), self.forbid_producers(), self.assertRaises(AssertionError):
                runner.offline_audit(row, saved, self.offline)

    def test_full_barrier_precedes_first_exact_call_and_saved_check_is_search_free(self):
        """All structural shards, including failures, exist before exact work begins."""
        failed = {'id': 'bad-input', 'status': 'input_error', 'reason': 'development geometry error',
                  'raw': None, 'geometry': None, 'adapted': None}
        with TemporaryDirectory(dir=TEMP_ROOT) as directory:
            root = Path(directory)
            rows = [deepcopy(self.row), failed]
            with self.isolated_files(root, rows):
                manifest, report, checked = root / 'manifest.json.gz', root / 'report.json.gz', root / 'check.json'
                runner.prepare(manifest)
                real = runner.solve_exact
                def after_barrier(*args, **kwargs):
                    """Inspect the complete exclusive index at the instant first search is called."""
                    index = runner.read_report(root / 'report.json.gz.producer.json.gz')
                    self.assertEqual((index['cases'], index['oracle_calls_before_checkpoint']), (2, 0))
                    self.assertEqual(len(index['checkpoints']), 2)
                    self.assertEqual(runner.bound_reference(index['checkpoints'][1])['status'], 'input_error')
                    return real(*args, **kwargs)
                with patch.object(runner, 'solve_exact', side_effect=after_barrier):
                    summary = runner.execute(manifest, report)
                self.assertEqual((summary['cases'], summary['input_errors']), (2, 1))
                self.assertFalse(summary['passed'])
                with self.forbid_producers():
                    result = runner.check(manifest, report, checked)
                self.assertTrue(result['evidence_checked'])
                self.assertFalse(result['passed'])
                self.assertEqual((result['producer_reruns'], result['exact_solver_reruns']), (0, 0))
                for action in (lambda: runner.prepare(manifest), lambda: runner.execute(manifest, report),
                               lambda: runner.check(manifest, report, checked)):
                    with self.assertRaises(AssertionError):
                        action()

    def test_interruption_preserves_an_incomplete_report_without_an_oracle_call(self):
        """An interrupted production cannot fabricate a complete all-case barrier."""
        with TemporaryDirectory(dir=TEMP_ROOT) as directory:
            root = Path(directory)
            with self.isolated_files(root, [self.row]):
                manifest, report = root / 'manifest.json', root / 'report.json'
                runner.prepare(manifest)
                with patch.object(runner, 'structural_case', side_effect=KeyboardInterrupt), \
                        patch.object(runner, 'solve_exact', side_effect=AssertionError('must not search')), \
                        self.assertRaises(KeyboardInterrupt):
                    runner.execute(manifest, report)
                partial = runner.read_report(report)
                self.assertEqual((partial['status'], partial['passed'], partial['completed_producer_cases']), ('incomplete', False, 0))
                self.assertFalse((root / 'report.json.producer.json.gz').exists())

    def test_joint_counts_measure_same_input_structure_and_full_matrix_equality(self):
        """Zero extra deletion is labeled local same-input comparison, not a raw ablation."""
        summary = runner.summarize([self.offline])
        self.assertEqual(summary['joint_stages'], 4)
        self.assertEqual(summary['joint_relations_identical'], 4)
        self.assertEqual(summary['joint_domains_identical'], 4)
        for namespace in ('first_step', 'chain'):
            self.assertEqual(summary['joint_information'][namespace],
                             {'trial': {'unary': 0, 'binary': 0}, 'after': {'unary': 0, 'binary': 0}})


if __name__ == '__main__':
    unittest.main()
