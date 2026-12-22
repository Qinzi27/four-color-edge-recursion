"""Audit tiny paired controls without running the formal 86-input census.

Abstract contacts exercise evidence contracts; they are not asserted plane
drawings and are not additional mathematical experiment results. Fault
injection, where used, tests reporting rather than an observed solver defect.
"""

from contextlib import ExitStack, redirect_stdout
from copy import deepcopy
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import validate_quaternary_nogood_ablation as runner
from scripts import quaternary_history_nogoods as history
from scripts import quaternary_nogood_step as step
from scripts import quaternary_nogood_chain as chain


TEMP_ROOT = Path(__file__).resolve().parents[1] / 'outputs'


def fixture(raw=None, name='unit-pair'):
    """Return raw anchored contacts, explicitly outside a claimed geometry census."""
    if raw is None:
        raw = {'sides': ['A', 'B', 'C'], 'anchors': {'A': 1}, 'lines': [
            {'id': 'ab', 'left': 'A', 'right': 'B', 'kind': 'separator'}]}
    return {'id': name, 'cohort': 'unit', 'status': 'ready', 'reason': None, 'raw': raw,
            'geometry': None, 'adapted': None}


class NogoodAblationRunnerTests(unittest.TestCase):
    """Check both complete paths, saved-only replay and the all-arm barrier."""

    @classmethod
    def setUpClass(cls):
        """Produce one small real pair once; each arm receives its own raw audit."""
        cls.row = fixture()
        cls.saved = {mode: runner.structural_case(cls.row, mode) for mode in ('on', 'off')}
        cls.audits = {mode: runner.offline_audit(cls.row, cls.saved[mode])
                      for mode in ('on', 'off')}

    def forbid_producers(self, solver=True):
        """Forbid wrappers and nested generation aliases during saved replay."""
        stack = ExitStack()
        for name in ('solve_ablation', 'solve_triangle_saturation', 'take_low_color_step',
                     'continue_low_color_chain'):
            stack.enter_context(patch.object(runner.core, name,
                                             side_effect=AssertionError('ablation producer rerun')))
        for name in ('prepare_history_base', 'probe_history_pair', 'propagate_history_nogoods'):
            stack.enter_context(patch.object(history, name,
                                             side_effect=AssertionError('history producer rerun')))
        stack.enter_context(patch.object(step, 'take_low_color_step',
                                         side_effect=AssertionError('first event producer rerun')))
        stack.enter_context(patch.object(chain, 'continue_low_color_chain',
                                         side_effect=AssertionError('continuation producer rerun')))
        if solver:
            stack.enter_context(patch.object(runner, 'solve_exact',
                                             side_effect=AssertionError('runner exact search rerun')))
            stack.enter_context(patch('scripts.exact_extendibility_oracle.solve_exact',
                                     side_effect=AssertionError('exact module search rerun')))
        return stack

    def isolated_files(self, root, rows):
        """Keep exclusive files, hashes and barriers while isolating formal ancestry."""
        stack = ExitStack()
        stack.enter_context(patch.object(runner, 'ROOT', root))
        stack.enter_context(patch.object(runner, 'sources', return_value={}))
        stack.enter_context(patch.object(runner, 'population', return_value={'cases': deepcopy(rows)}))
        stack.enter_context(patch.object(runner, 'verify_population', side_effect=lambda value: value))
        stack.enter_context(redirect_stdout(StringIO()))
        return stack

    def test_off_census_is_shared_but_no_initial_pair_probe_executes(self):
        """Opportunity counts and actual probes have distinct, mode-bound meanings."""
        on, off = (self.saved[mode]['result'] for mode in ('on', 'off'))
        self.assertEqual(on['base'], off['base'])
        self.assertEqual(on['selection'], off['selection'])
        self.assertGreater(len(on['probes']), 0)
        self.assertEqual(off['probes'], [])
        self.assertEqual(off['closure']['records'], [])
        with patch.object(history, 'probe_history_pair', side_effect=AssertionError('off probe')):
            saved = runner.structural_case(self.row, 'off')
        self.assertEqual(saved['status'], 'complete')
        self.assertEqual(saved['result'], off)
        self.assertEqual(self.audits['off']['summary']['pair_probes'], 0)

    def test_both_arms_audit_initialization_first_step_and_all_chain_prefixes(self):
        """Fresh decisions remain separate from the initialization and earlier evidence."""
        for mode in ('on', 'off'):
            audit = self.audits[mode]
            with self.subTest(mode=mode):
                self.assertEqual([s['namespace'] for s in audit['steps']], ['first_step', 'chain'])
                self.assertEqual([s['literal'] for s in audit['steps']], [['B', 2], ['C', 1]])
                self.assertEqual(audit['summary']['new_events'], 2)
                self.assertEqual(audit['summary']['actual_prefix_obligations'], 6)
                self.assertGreater(audit['summary']['initial_deletion_obligations'], 0)
                self.assertTrue(audit['summary']['passed'])
                self.assertIsNone(audit['summary']['first_lost_extendibility'])

    def test_saved_evidence_replays_without_production_or_oracle_search(self):
        """Each mode is replayable entirely from its own certificates and trace."""
        for mode in ('on', 'off'):
            with self.subTest(mode=mode), self.forbid_producers():
                checked = runner.offline_audit(self.row, self.saved[mode], deepcopy(self.audits[mode]))
            self.assertEqual(checked, self.audits[mode])

    def test_saved_mode_identity_cannot_be_relabelled(self):
        """The external arm label and embedded producer intervention must agree."""
        for field in ('outer', 'inner', 'input'):
            saved = deepcopy(self.saved['on'])
            if field == 'outer':
                saved['mode'] = 'off'
            elif field == 'inner':
                saved['result']['mode'] = 'off'
            else:
                saved['input_sha256'] = '0' * 64
            with self.subTest(field=field), self.forbid_producers(), self.assertRaises(AssertionError):
                runner.offline_audit(self.row, saved, self.audits['on'])

    def test_mutated_saved_queries_prefixes_and_certificates_are_rejected(self):
        """Final solved status cannot conceal corrupted intermediate evidence."""
        for mode in ('on', 'off'):
            for field in ('query', 'obligation', 'local_index', 'steps', 'witness', 'summary', 'certificate'):
                evidence = deepcopy(self.audits[mode])
                if field == 'query':
                    evidence['oracle_records'][0]['anchors'] = []
                elif field == 'obligation':
                    evidence['obligations'].pop()
                elif field == 'local_index':
                    evidence['obligations'][0]['local_oracle_index'] = 999
                elif field == 'steps':
                    evidence['steps'].reverse()
                elif field == 'witness':
                    evidence['witnesses'][0]['retained'] = False
                elif field == 'summary':
                    evidence['summary']['new_events'] -= 1
                else:
                    evidence['oracle_records'][0]['result']['witness'][1] = 1
                with self.subTest(mode=mode, field=field), self.forbid_producers(), \
                        self.assertRaises((AssertionError, ValueError)):
                    runner.offline_audit(self.row, self.saved[mode], evidence)

    def test_mutated_first_or_chain_event_is_not_hidden_by_unchanged_final_status(self):
        """Complete structural replay binds the actual event order and every premise."""
        for field in ('first', 'chain', 'initial'):
            saved = deepcopy(self.saved['off'])
            if field == 'first':
                saved['result']['first_step']['literal'][1] = 4
            elif field == 'chain':
                saved['result']['chain']['events'][0]['commitments_before'] = {}
            else:
                saved['result']['base']['scope']['prefix']['run']['decision_limit'] = 1
            with self.subTest(field=field), self.forbid_producers(), self.assertRaises(AssertionError):
                runner.offline_audit(self.row, saved, self.audits['off'])

    def test_unknown_stays_unresolved_even_when_off_structure_finishes(self):
        """No exact budget means unknown, never SAT, UNSAT, or a passed audit."""
        with patch.dict(runner.RESOURCES, {'oracle_node_limit': 0}):
            evidence = runner.offline_audit(self.row, self.saved['off'])
            with self.forbid_producers():
                runner.offline_audit(self.row, self.saved['off'], evidence)
        summary = evidence['summary']
        self.assertEqual(summary['initial_exact_status'], 'unknown')
        self.assertTrue(summary['completed'])
        self.assertFalse(summary['passed'])
        self.assertGreater(summary['unknown_obligations'], 0)
        self.assertEqual(summary['verified_unsat_deletions'], 0)
        self.assertTrue(all(w['retained'] is None for w in evidence['witnesses']))

    def test_terminal_and_initial_conflict_have_no_invented_events(self):
        """A valid terminal and invalid initial anchoring have distinct conclusions."""
        controls = [
            (fixture({'sides': ['A'], 'anchors': {'A': 1}, 'lines': []}), 'sat', True),
            (fixture({'sides': ['A', 'B'], 'anchors': {'A': 1, 'B': 1}, 'lines': [
                {'id': 'ab', 'left': 'A', 'right': 'B', 'kind': 'separator'}]}), 'unsat', False),
        ]
        for row, expected, passed in controls:
            for mode in ('on', 'off'):
                with self.subTest(expected=expected, mode=mode):
                    saved = runner.structural_case(row, mode)
                    audit = runner.offline_audit(row, saved)
                    with self.forbid_producers():
                        runner.offline_audit(row, saved, audit)
                    self.assertEqual(audit['summary']['initial_exact_status'], expected)
                    self.assertEqual(audit['summary']['new_events'], 0)
                    self.assertEqual(audit['summary']['passed'], passed)

    def test_execution_order_alternates_modes_without_dropping_a_pair(self):
        """Predetermined order balancing is independent of outcomes and elapsed time."""
        rows = [fixture(name='a'), fixture(name='b'), fixture(name='c')]
        order = [(index, row['id'], mode) for index, row, mode in runner.execution_order(rows)]
        self.assertEqual(order, [(0, 'a', 'on'), (0, 'a', 'off'),
                                 (1, 'b', 'off'), (1, 'b', 'on'),
                                 (2, 'c', 'on'), (2, 'c', 'off')])

    def test_pair_comparison_tracks_full_states_and_decisions_separately(self):
        """Equal final colors cannot stand in for equality of all intermediate states."""
        with self.forbid_producers():
            same = runner.compare_pair(self.row, self.saved['on'], self.saved['off'])
        for field in ('initial_base_identical', 'initial_selection_identical',
                      'event_sequence_identical', 'state_path_identical', 'final_state_identical'):
            self.assertTrue(same[field])
        self.assertIsNone(same['first_difference'])
        self.assertEqual((same['initial_extra_unary'], same['initial_extra_binary']), (0, 0))

        # This deliberate intermediate bit corruption is a comparator control,
        # not valid producer evidence; full structural replay must reject it.
        off = deepcopy(self.saved['off'])
        off['result']['first_step']['trial']['closure']['relations'][1][2] ^= 1
        compared = runner.compare_pair(self.row, self.saved['on'], off)
        self.assertTrue(compared['event_sequence_identical'])
        self.assertTrue(compared['final_state_identical'])
        self.assertFalse(compared['state_path_identical'])
        self.assertEqual(compared['first_difference']['off_stage'], 'event-0-trial')
        with self.forbid_producers(), self.assertRaises(AssertionError):
            runner.verify_structure(self.row, off)

        # Selection evidence is separately compared even if copied state
        # containers have not been changed by this synthetic mutation.
        off = deepcopy(self.saved['off'])
        off['result']['first_step']['selection']['reason'] = 'synthetic change'
        compared = runner.compare_pair(self.row, self.saved['on'], off)
        self.assertFalse(compared['event_sequence_identical'])
        self.assertTrue(compared['state_path_identical'])
        self.assertTrue(compared['final_state_identical'])

    def test_fault_injected_commit_locates_first_loss_with_real_raw_certificates(self):
        """Test first-loss accounting, not a claimed failure of the actual algorithm.

        Only structural acceptance is bypassed. The raw graph, obligation
        extraction, exact solver and certificate verifier remain real: A=1,
        B=1 contradict the existing A--B edge. Later UNSAT prefixes must not
        become additional transitions from SAT to UNSAT.
        """
        checked = runner.verify_structure(self.row, self.saved['off'])
        saved = deepcopy(self.saved['off'])
        first = saved['result']['first_step']
        first['literal'] = ['B', 1]
        first['commitments_after']['B'] = 1
        continuation = saved['result']['chain']
        continuation['initial_state']['commitments']['B'] = 1
        continuation['final_state']['commitments']['B'] = 1
        for event in continuation['events']:
            event['commitments_before']['B'] = 1
            event['commitments_after']['B'] = 1
        with patch.object(runner, 'verify_structure', return_value=checked):
            audit = runner.offline_audit(self.row, saved)
        first_loss = audit['summary']['first_lost_extendibility']
        self.assertEqual((first_loss['step_index'], first_loss['namespace'], first_loss['literal']),
                         (0, 'first_step', ['B', 1]))
        self.assertEqual((first_loss['before_status'], first_loss['after_status']), ('sat', 'unsat'))
        self.assertEqual(sum(s['lost_extendibility'] for s in audit['steps']), 1)
        self.assertEqual((audit['steps'][1]['before_status'], audit['steps'][1]['after_status']),
                         ('unsat', 'unsat'))
        before = audit['oracle_records'][first_loss['before_oracle_index']]
        after = audit['oracle_records'][first_loss['after_oracle_index']]
        self.assertEqual(before['anchors'], [[0, 1]])
        self.assertEqual(after['anchors'], [[0, 1], [1, 1]])
        self.assertIsNotNone(before['result']['witness'])
        self.assertIsNotNone(after['result']['certificate'])
        self.assertFalse(audit['summary']['passed'])
        with self.forbid_producers(), self.assertRaises(AssertionError):
            runner.offline_audit(self.row, saved, audit)

    def test_raw_actual_queries_have_no_derived_or_temporary_assumptions(self):
        """The oracle sees physical edges, original anchors and actual commitments."""
        for mode in ('on', 'off'):
            audit = self.audits[mode]
            actual = [item for item in audit['obligations'] if item['kind'] == 'extendibility']
            for item in actual:
                if item['namespace'] == 'initial':
                    commits = {}
                elif item['namespace'] == 'first_step':
                    commits = self.saved[mode]['result']['first_step']['commitments_' + item['phase']]
                else:
                    states = {(index, phase): value for index, phase, value in
                              runner.chain_audit.actual_prefixes(self.saved[mode]['result']['chain'])}
                    commits = states[item['event_index'], item['phase']]['commitments']
                _, _, fixed = runner.step_audit.raw_problem(self.row, commits)
                self.assertEqual(audit['oracle_records'][item['oracle_index']]['anchors'],
                                 [[i, color] for i, color in sorted(fixed.items())])
        contaminated = deepcopy(self.row)
        contaminated['raw']['states'] = {'B': '1110'}
        with self.assertRaises(AssertionError):
            runner.requested_queries(contaminated, self.saved['off']['result'])

    def test_all_four_shards_precede_exact_calls_and_saved_check_is_search_free(self):
        """Two tiny pairs exercise the same all-arm barrier as the formal 172 runs."""
        failed = {'id': 'bad-input', 'cohort': 'unit', 'status': 'input_error',
                  'reason': 'development geometry error', 'raw': None,
                  'geometry': None, 'adapted': None}
        with TemporaryDirectory(dir=TEMP_ROOT) as directory:
            root = Path(directory)
            with self.isolated_files(root, [self.row, failed]):
                manifest, report, checked = root / 'manifest.json.gz', root / 'run.json.gz', root / 'check.json'
                runner.prepare(manifest)
                original, calls = runner.solve_exact, []
                def after_barrier(*args, **kwargs):
                    """Read all exclusive files at the instant exact information is first obtained."""
                    index = runner.read_report(root / 'run.json.gz.producer.json.gz')
                    self.assertEqual((index['status'], index['runs'], index['oracle_calls_before_checkpoint']),
                                     ('complete', 4, 0))
                    refs = index['checkpoints']
                    self.assertEqual([(r['id'], r['mode']) for r in refs],
                                     [(self.row['id'], 'on'), (self.row['id'], 'off'),
                                      ('bad-input', 'off'), ('bad-input', 'on')])
                    shards = [runner.bound_reference(ref['artifact']) for ref in refs]
                    self.assertEqual([s['status'] for s in shards],
                                     ['complete', 'complete', 'input_error', 'input_error'])
                    calls.append(True)
                    return original(*args, **kwargs)
                with patch.object(runner, 'solve_exact', side_effect=after_barrier):
                    summary = runner.execute(manifest, report)
                self.assertGreater(len(calls), 0)
                self.assertEqual((summary['pairs'], summary['runs']), (2, 4))
                self.assertEqual([summary['by_mode'][mode]['input_errors'] for mode in ('on', 'off')], [1, 1])
                self.assertFalse(summary['passed'])
                with self.forbid_producers():
                    result = runner.check(manifest, report, checked)
                self.assertTrue(result['evidence_checked'])
                self.assertFalse(result['passed'])
                self.assertEqual((result['producer_reruns'], result['exact_solver_reruns']), (0, 0))

                # Outer mode binding is needed even when both raw audit bodies
                # happen to coincide. Comparison summaries are also rebuilt.
                for mutation in ('mode', 'comparison'):
                    changed = deepcopy(runner.read_report(report))
                    if mutation == 'mode':
                        changed['audits'][0]['mode'] = 'off'
                    else:
                        changed['comparisons'][0]['state_path_identical'] = False
                    altered = root / ('tampered-' + mutation + '.json.gz')
                    runner.write_new(altered, changed)
                    with self.subTest(mutation=mutation), self.forbid_producers(), self.assertRaises(AssertionError):
                        runner.check(manifest, altered, root / ('failed-check-' + mutation + '.json'))
                for action in (lambda: runner.prepare(manifest), lambda: runner.execute(manifest, report),
                               lambda: runner.check(manifest, report, checked)):
                    with self.assertRaises(AssertionError):
                        action()

    def test_interruption_cannot_open_the_exact_stage_or_fabricate_the_barrier(self):
        """Persist an explicit incomplete run when production is interrupted."""
        with TemporaryDirectory(dir=TEMP_ROOT) as directory:
            root = Path(directory)
            with self.isolated_files(root, [self.row]):
                manifest, report = root / 'manifest.json', root / 'run.json'
                runner.prepare(manifest)
                with patch.object(runner, 'structural_case', side_effect=KeyboardInterrupt), \
                        patch.object(runner, 'solve_exact', side_effect=AssertionError('must not search')), \
                        self.assertRaises(KeyboardInterrupt):
                    runner.execute(manifest, report)
                partial = runner.read_report(report)
                self.assertEqual((partial['status'], partial['passed'], partial['completed_producer_runs']),
                                 ('incomplete', False, 0))
                self.assertFalse((root / 'run.json.producer.json.gz').exists())


if __name__ == '__main__':
    unittest.main()
