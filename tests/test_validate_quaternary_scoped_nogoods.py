"""Exercise finite-audit independence, phase isolation and artifact tampering.

These tiny deterministic development fixtures never open the formal census or
its saved reports. Real structural probes/checkers and raw enumeration run.
"""

from contextlib import ExitStack, redirect_stdout
from copy import deepcopy
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import validate_quaternary_scoped_nogoods as runner


def fixture_row(key='tiny', role='empty'):
    """Use a single physical edge, whose two colors must differ."""
    return {'id': key + '-' + role, 'graph_id': key, 'family': 'test-only', 'role': role,
            'document': runner.make_document(2, [(0, 1)]),
            'commitments': {'v0': 1} if role == 'commit' else {},
            'assumptions': {'v0': 1} if role == 'assume' else {}}


def saved_scope(row):
    """Generate one complete tiny scope before any unit-test offline checking."""
    base = runner.core.prepare_scope(runner.row_scope(row))
    pairs = runner.core.candidate_pairs(base)
    probes = [runner.core.probe_pair(base, pair) for pair in pairs]
    return {'id': row['id'], 'input_sha256': runner.digest(row), 'base': base,
            'pairs': pairs, 'probes': probes,
            'overlay': runner.core.apply_nogoods(base, [p for p in probes if p['status'] == 'learned']),
            'producer_seconds': 0.0}


class ScopedNogoodFiniteAuditTests(unittest.TestCase):
    """Verify executable audit behavior rather than restating helper arithmetic."""

    @classmethod
    def setUpClass(cls):
        """Share immutable tiny evidence to keep whole-repository tests bounded."""
        cls.row = fixture_row()
        cls.saved = saved_scope(cls.row)

    def isolated_files(self, root, rows):
        """Replace ancestry only, retaining real exclusive I/O and byte hashes."""
        stack = ExitStack()
        stack.enter_context(patch.object(runner, 'ROOT', root))
        stack.enter_context(patch.object(runner, 'PARENT', 'parent.json'))
        stack.enter_context(patch.object(runner, 'sources', return_value={}))
        stack.enter_context(patch.object(runner, 'census', return_value=deepcopy(rows)))
        stack.enter_context(redirect_stdout(StringIO()))
        runner.write_new(root / 'parent.json', {'fixture': True})
        return stack

    def forbid_producers(self):
        """Saved checks may replay checkers but may not generate new answers."""
        stack = ExitStack()
        for name in ('prepare_scope', 'candidate_pairs', 'probe_pair', 'apply_nogoods',
                     'propagate_owned_contacts'):
            stack.enter_context(patch.object(runner.core, name, side_effect=AssertionError('producer rerun')))
        return stack

    def test_complete_census_has_explicit_roles_without_quotients(self):
        """All 75 labeled small graphs and six bipyramid fixtures are present."""
        rows = runner.census()
        counts = runner.declared_counts(rows)
        self.assertEqual((counts['graphs'], counts['scopes'], counts['max_vertices']), (81, 243, 7))
        self.assertEqual(len({r['id'] for r in rows}), 243)
        for i in range(0, len(rows), 3):
            self.assertEqual([r['role'] for r in rows[i:i + 3]], ['empty', 'commit', 'assume'])
            self.assertEqual(rows[i]['document'], rows[i + 2]['document'])
        by_size = {}
        for row in rows:
            if row['family'] == 'all-labeled-simple-1-to-4' and row['role'] == 'empty':
                n = len(row['document']['sides'])
                by_size[n] = by_size.get(n, 0) + 1
        self.assertEqual(by_size, {1: 1, 2: 2, 3: 8, 4: 64})

    def test_raw_enumeration_ignores_domains_and_bridge_point_contacts(self):
        """Independent support uses only separator edges and literal premises."""
        row = fixture_row()
        row['document']['lines'] = [{'id': 'bridge', 'left': 'v0', 'right': 'v0', 'kind': 'bridge'}]
        row['document']['point_contacts'] = [{'sides': ['v0', 'v1']}]
        self.assertEqual(len(runner.raw_assignments(row)), 16)
        row['assumptions'] = {'v0': 1}
        self.assertEqual(len(runner.raw_assignments(row)), 4)
        row['document']['lines'].append({'id': 'edge', 'left': 'v0', 'right': 'v1', 'kind': 'separator'})
        self.assertEqual(len(runner.raw_assignments(row)), 3)

    def test_saved_scope_checker_cannot_rerun_producer(self):
        """Every edge pair has one independent complete witness, all inconclusive."""
        with self.forbid_producers():
            result = runner.verify_scope_row(self.row, deepcopy(self.saved))
        self.assertTrue(result['passed'])
        self.assertEqual(result['legal_assignments'], 12)
        self.assertEqual(len(result['pairs']), 12)
        self.assertTrue(all(r['support_count'] == 1 and r['status'] == 'inconclusive' for r in result['pairs']))
        self.assertGreater(result['trial_nested_outcomes_checked'], len(result['pairs']))

    def test_pair_coverage_and_overlay_tampering_are_rejected(self):
        """A dropped probe or any additional directed deletion invalidates evidence."""
        for mode in ('missing-pair', 'extra-deletion', 'domain', 'scope-role', 'summary-label'):
            bad = deepcopy(self.saved)
            if mode == 'missing-pair':
                bad['pairs'].pop()
                bad['probes'].pop()
            elif mode == 'extra-deletion':
                bad['overlay']['relations'][0][1] = 0
            elif mode == 'domain':
                bad['overlay']['domains'][0] = [1]
            elif mode == 'scope-role':
                bad['base']['scope']['assumptions'] = {'v0': 1}
            else:
                bad['probes'][0]['status'] = 'learned'
            with self.subTest(mode=mode), self.assertRaises(AssertionError), self.forbid_producers():
                runner.verify_scope_row(self.row, bad)

    def test_preservation_checks_all_directed_pairs_and_conflict_status(self):
        """An interior projection cannot discard a witness hidden by final repair."""
        outcome = {'side_order': ['v0'], 'domains': [[1, 2, 3, 4]], 'relations': [[0x8421]]}
        runner.preserve([(1,)], ['v0'], outcome)
        bad = deepcopy(outcome)
        bad['status'] = 'conflict'
        with self.assertRaises(AssertionError):
            runner.preserve([(1,)], ['v0'], bad)
        bad = deepcopy(outcome)
        bad['relations'][0][0] &= ~1
        with self.assertRaises(AssertionError):
            runner.preserve([(1,)], ['v0'], bad)

    def test_producer_barrier_and_saved_only_end_to_end_check(self):
        """Both scopes are durably saved before the first raw assignment search."""
        rows = [fixture_row(), fixture_row(role='commit')]
        with TemporaryDirectory() as folder:
            root = Path(folder)
            with self.isolated_files(root, rows):
                manifest, report, checked = root / 'manifest.json', root / 'result.json.gz', root / 'check.json'
                runner.prepare(manifest)
                original = runner.raw_assignments
                visits = []
                def verify_barrier(row):
                    """Prove the complete index and every shard precede enumeration."""
                    producer = runner.read_report(root / 'result.json.gz.producer.json.gz')
                    self.assertEqual(producer['scopes'], 2)
                    self.assertEqual(len(producer['checkpoints']), 2)
                    for ref in producer['checkpoints']:
                        runner.bound_reference(ref)
                    visits.append(row['id'])
                    return original(row)
                with patch.object(runner, 'raw_assignments', side_effect=verify_barrier):
                    summary = runner.execute(manifest, report)
                self.assertEqual(visits, [row['id'] for row in rows])
                self.assertEqual(summary['pairs'], 12)
                self.assertEqual(summary['legal_assignments'], 15)
                with self.forbid_producers():
                    result = runner.check(manifest, report, checked)
                self.assertTrue(result['passed'])
                self.assertEqual(result['producer_reruns'], 0)
                self.assertEqual(result['summary'], summary)
                with self.assertRaises(AssertionError):
                    runner.execute(manifest, report)
                with self.assertRaises(AssertionError):
                    runner.check(manifest, report, checked)

    def test_saved_summary_must_be_recomputed_and_report_bytes_bound(self):
        """Changing a passed report's numeric claim cannot pass its saved audit."""
        rows = [fixture_row(role='commit')]
        with TemporaryDirectory() as folder:
            root = Path(folder)
            with self.isolated_files(root, rows):
                manifest, report = root / 'manifest.json', root / 'result.json'
                runner.prepare(manifest)
                runner.execute(manifest, report)
                bad = runner.read_report(report)
                bad['summary']['learned'] = 123
                changed = root / 'changed.json'
                runner.write_new(changed, bad)
                with self.assertRaises(AssertionError), self.forbid_producers():
                    runner.check(manifest, changed, root / 'check.json')

    def test_resource_exhaustion_is_incomplete_without_offline_search(self):
        """A failed producer stage preserves shards but cannot claim UNSAT/pass."""
        rows = [fixture_row()]
        with TemporaryDirectory() as folder:
            root = Path(folder)
            with self.isolated_files(root, rows):
                manifest, report = root / 'manifest.json', root / 'result.json'
                runner.prepare(manifest)
                with patch.object(runner.core, 'prepare_scope', side_effect=TimeoutError('fixture bound')), \
                     patch.object(runner, 'raw_assignments', side_effect=AssertionError('offline too early')):
                    with self.assertRaises(TimeoutError):
                        runner.execute(manifest, report)
                failed = runner.read_report(report)
                self.assertEqual(failed['status'], 'incomplete')
                self.assertFalse(failed['passed'])
                self.assertEqual(failed['completed_producer_scopes'], 0)
                with self.assertRaises(AssertionError):
                    runner.check(manifest, report, root / 'check.json')

    def test_exclusive_files_references_and_typed_json(self):
        """No artifact can be silently overwritten or rebound to other bytes."""
        with TemporaryDirectory() as folder:
            root = Path(folder)
            with patch.object(runner, 'ROOT', root):
                path = root / 'a.json.gz'
                runner.write_new(path, {'a': 1})
                ref = runner.reference(path)
                self.assertEqual(runner.bound_reference(ref), {'a': 1})
                with self.assertRaises(FileExistsError):
                    runner.write_new(path, {'a': 2})
                ref['sha256'] = 'bad'
                with self.assertRaises(AssertionError):
                    runner.bound_reference(ref)
                with self.assertRaises(AssertionError):
                    runner.same(True, 1, 'strict boolean')

    def test_clock_metadata_rejects_nonfinite_negative_and_out_of_bounds(self):
        """Resource evidence must not accept NaN, booleans or fabricated limits."""
        runner.duration(0.0, 120, 'fixture')
        runner.duration(120, 120, 'fixture')
        for value in (-1, True, '1', float('nan'), float('inf'), 120.001):
            with self.subTest(value=value), self.assertRaises(AssertionError):
                runner.duration(value, 120, 'fixture')


if __name__ == '__main__':
    unittest.main()
