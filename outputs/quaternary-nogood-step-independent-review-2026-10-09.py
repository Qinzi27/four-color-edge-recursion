"""Post-freeze stdlib-only review of the saved 2026-10-09 single-step experiment.

This supplemental script is not one of the 334 frozen mathematical sources.
It verifies byte references, full parent/event identities, raw query premises,
phase deduplication, SAT witnesses and independently reconstructed statistics.
It does not run producers, exact search, project proof checkers or UNSAT-tree
verification. The separately saved formal check supplies the latter evidence.
Archive-next-event comparisons are retrospective and never guide production.
"""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import gzip
import json
import math
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = 'outputs/quaternary-nogood-step-manifest-2026-10-09.json.gz'
REPORT = 'outputs/quaternary-nogood-step-2026-10-09.json.gz'
CHECK = 'outputs/quaternary-nogood-step-check-2026-10-09.json'
VERSION = 'post-freeze-stdlib-nogood-step-review-v1'


def require(condition, message):
    """Keep review failures active even under optimized Python execution."""
    if not condition:
        raise AssertionError(message)


def canonical(value):
    """Compare full JSON while preserving bool/int and integer/float distinctions."""
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(',', ':'), allow_nan=False)


def same(actual, expected, message):
    """Use full typed values, not only hashes or Python's permissive equality."""
    require(canonical(actual) == canonical(expected), message)


def digest(value):
    """Hash mathematical JSON separately from compressed artifact bytes."""
    return sha256(canonical(value).encode('utf-8')).hexdigest()


def checksum(path):
    """Read exact frozen source/artifact bytes without changing line endings."""
    return sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    """Parse deterministic gzip JSON or ordinary JSON using the standard library."""
    path = Path(path)
    raw = path.read_bytes()
    return json.loads((gzip.decompress(raw) if path.suffix == '.gz' else raw).decode('utf-8'))


def reference(path):
    """Keep supplemental output portable and free of private machine paths."""
    path = Path(path).resolve()
    return {'path': path.relative_to(ROOT.resolve()).as_posix(), 'sha256': checksum(path)}


def bind(ref, checked):
    """Validate an exact referenced file before parsing it, including cached paths."""
    require(type(ref) is dict and set(ref) == {'path', 'sha256'}, 'reference schema')
    path = (ROOT / ref['path']).resolve()
    path.relative_to(ROOT.resolve())
    same(checksum(path), ref['sha256'], 'reference changed: ' + ref['path'])
    checked[ref['path']] = ref['sha256']
    return path


def write_new(path, value):
    """Never replace an existing supplemental result or frozen report."""
    with Path(path).open('x', encoding='utf-8', newline='\n') as handle:
        json.dump(value, handle, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False)
        handle.write('\n')


def relation_pairs(mask):
    """Decode ordered color pairs independently of producer matrix helpers."""
    require(type(mask) is int and 0 <= mask <= 65535, 'literal relation mask')
    return {(a, b) for a in range(1, 5) for b in range(1, 5)
            if mask & (1 << (4 * (a - 1) + b - 1))}


def matrix_pairs(matrix, n):
    """Check basic matrix typing, diagonals and transpose consistency."""
    require(type(matrix) is list and len(matrix) == n and all(type(row) is list and len(row) == n for row in matrix), 'matrix shape')
    sets = [[relation_pairs(mask) for mask in row] for row in matrix]
    for i in range(n):
        require(all(a == b for a, b in sets[i][i]), 'off-diagonal pair in unary relation')
        for j in range(n):
            same(sorted(sets[i][j]), sorted((b, a) for a, b in sets[j][i]), 'matrix transpose')
    return sets


def raw_problem(raw, commitments):
    """Derive oracle input from raw separators and literal anchors only."""
    require(not raw.get('states') and not raw.get('equal_names') and not raw.get('different_names'), 'derived raw premise')
    names = raw['sides']
    positions = {name: i for i, name in enumerate(names)}
    edges = sorted({tuple(sorted((positions[line['left']], positions[line['right']])))
                    for line in raw['lines'] if line['kind'] == 'separator'})
    require(all(a != b for a, b in edges), 'separator self-edge')
    fixed = {}
    for source in (raw.get('anchors', {}), commitments):
        for side, color in source.items():
            require(side in positions and type(color) is int and color in range(1, 5), 'literal anchor')
            i = positions[side]
            require(i not in fixed or fixed[i] == color, 'anchor overwrite')
            fixed[i] = color
    return names, edges, fixed


def deletions(names, baseline, final, fixed):
    """Rebuild all unary and unordered binary deletions with independent set differences."""
    old, new = matrix_pairs(baseline, len(names)), matrix_pairs(final, len(names))
    require(all(new[i][j] <= old[i][j] for i in range(len(names)) for j in range(len(names))), 'relations grew')
    removed = []
    for i, side in enumerate(names):
        for color in sorted(a for a, _ in old[i][i] - new[i][i]):
            if i not in fixed or fixed[i] == color:
                removed.append({'kind': 'unary', 'literals': [[side, color]]})
    for i, j in combinations(range(len(names)), 2):
        for a, b in sorted(old[i][j] - new[i][j]):
            if (i not in fixed or fixed[i] == a) and (j not in fixed or fixed[j] == b):
                removed.append({'kind': 'pair', 'literals': [[names[i], a], [names[j], b]]})
    return removed


def phases(event):
    """Separate persistent states from the temporary one-literal trial."""
    parent = event['parent']
    result = [('before', event['commitments_before'], parent['closure']['relations'], parent['domains'])]
    if event['kind'] != 'terminal':
        side, color = event['literal']
        trial = {**event['commitments_before'], side: color}
        result += [('trial', trial, event['trial']['closure']['relations'], event['trial']['domains']),
                   ('after', event['commitments_after'], event['after']['closure']['relations'], event['after']['domains'])]
    return result


def queries_and_obligations(raw, event):
    """Reconstruct phase-labelled obligations and scope-local query deduplication."""
    names, edges, _ = raw_problem(raw, event['commitments_before'])
    positions = {name: i for i, name in enumerate(names)}
    queries, indices, obligations = [], {}, []
    def add(kind, phase, commitments, literals, expected):
        """Deduplicate immutable integer tuples, independently of JSON key serialization."""
        _, _, fixed = raw_problem(raw, commitments)
        for side, color in literals:
            i = positions[side]
            require(i not in fixed or fixed[i] == color, 'query contradicts anchor')
            fixed[i] = color
        identity = tuple(sorted(fixed.items()))
        if identity not in indices:
            indices[identity] = len(queries)
            queries.append([list(pair) for pair in identity])
        obligations.append({'kind': kind, 'phase': phase, 'literals': literals,
                            'expected': expected, 'oracle_index': indices[identity]})
    add('extendibility', 'before', event['commitments_before'], [], 'sat')
    if event['kind'] == 'reject':
        add('rejection', 'trial', event['commitments_before'], [event['literal']], 'unsat')
    if event['kind'] != 'terminal':
        add('extendibility', 'after', event['commitments_after'], [], 'sat')
    baseline = event['parent']['base']['outcome']['relations']
    for phase, commitments, matrix, _ in phases(event):
        _, _, fixed = raw_problem(raw, commitments)
        for item in deletions(names, baseline, matrix, fixed):
            add(item['kind'], phase, commitments, item['literals'], 'unsat')
    return names, edges, queries, obligations


def witness_valid(names, edges, fixed, witness):
    """Check saved SAT colors directly against raw edges, without any search."""
    return (type(witness) is list and len(witness) == len(names)
            and all(type(color) is int and color in range(1, 5) for color in witness)
            and all(witness[i] == color for i, color in fixed.items())
            and all(witness[a] != witness[b] for a, b in edges))


def review_scope(row, saved, audit, seed, original):
    """Rebuild a scope's arithmetic and post-hoc comparator, without proving UNSAT trees."""
    same([saved['id'], saved['input_sha256']], [row['id'], digest(row)], 'new shard identity')
    event = saved['event']
    same(event['parent'], seed, 'full consumed parent closure')
    raw = seed['base']['scope']['original_input']
    same(raw, original['raw_document'], 'raw source identity')
    same(seed['base']['scope']['commitments'], event['commitments_before'], 'actual inherited commitments')
    require(event['kind'] in ('terminal', 'commit', 'reject'), 'event kind')
    same([event['old_colors_read'], event['oracle_feedback_to_producer']], [False, False], 'producer feedback flags')
    if event['kind'] == 'terminal':
        same([event['literal'], event['trial'], event['after']], [None, None, None], 'terminal new event')
        same(event['commitments_after'], event['commitments_before'], 'terminal commitments')
    else:
        side, color = event['literal']
        require(type(color) is int, 'literal color type')
        same(color, min(seed['domains'][raw['sides'].index(side)]), 'lowest surviving candidate')
        expected = dict(event['commitments_before'])
        if event['kind'] == 'commit':
            expected[side] = color
            same(event['trial'], event['after'], 'commit retains entire trial')
        same(event['commitments_after'], expected, 'one monotone actual event')
    names, edges, queries, obligations = queries_and_obligations(raw, event)
    records = audit['oracle_records']
    same(len(records), len(queries), 'exact query coverage')
    statuses = Counter()
    for query, record in zip(queries, records):
        same(record['anchors'], query, 'raw exact premises')
        result = record['result']
        same(result['input_sha256'], digest({'n': len(names), 'edges': [list(edge) for edge in edges], 'anchors': query}), 'exact input hash')
        require(result['status'] in ('sat', 'unsat', 'unknown'), 'exact status')
        same(result['node_limit'], 200000, 'exact bound')
        require(type(result['nodes']) is int and 0 <= result['nodes'] <= result['node_limit'], 'exact node telemetry')
        statuses[result['status']] += 1
        if result['status'] == 'sat':
            require(witness_valid(names, edges, dict(query), result['witness']), 'invalid raw SAT witness')
        elif result['status'] == 'unsat':
            require(type(result['certificate']) is dict and result['witness'] is None, 'missing UNSAT evidence')
        else:
            require(result['certificate'] is None and result['witness'] is None, 'unknown makes evidence claim')
    counted = [{**item, 'status': records[item['oracle_index']]['result']['status']} for item in obligations]
    same(audit['obligations'], counted, 'all obligations and phase deduplication')
    before = counted[0]['status']
    after = next((o['status'] for o in counted if o['kind'] == 'extendibility' and o['phase'] == 'after'), before)
    witnesses = []
    for phase, _, matrix, domains in phases(event):
        if phase == 'trial':
            continue
        obligation = next(o for o in counted if o['kind'] == 'extendibility' and o['phase'] == phase)
        result = records[obligation['oracle_index']]['result']
        retained = None
        if result['status'] == 'sat':
            witness = result['witness']
            pairs = matrix_pairs(matrix, len(names))
            retained = (all(color in domains[i] for i, color in enumerate(witness))
                        and all((a, b) in pairs[i][j] for i, a in enumerate(witness) for j, b in enumerate(witness)))
        witnesses.append({'phase': phase, 'retained': retained})
    joint = []
    if event['kind'] != 'terminal':
        for phase in ('trial', 'after'):
            stage = event[phase]
            removed = deletions(names, stage['structural_outcome']['relations'], stage['closure']['relations'], {})
            joint.append({'phase': phase, 'unary': sum(o['kind'] == 'unary' for o in removed),
                          'binary': sum(o['kind'] == 'pair' for o in removed)})
    deleted = [o for o in counted if o['kind'] in ('unary', 'pair')]
    unknown = sum(o['status'] == 'unknown' for o in counted)
    failed = sum(o['status'] != 'unknown' and o['status'] != o['expected'] for o in counted)
    final = event['parent'] if event['kind'] == 'terminal' else event['after']
    summary = {'id': row['id'], 'kind': event['kind'], 'literal': event['literal'],
               'before_status': before, 'after_status': after, 'final_status': final['status'],
               'new_trials': int(event['kind'] != 'terminal'), 'new_commits': int(event['kind'] == 'commit'),
               'new_rejections': int(event['kind'] == 'reject'), 'lost_extendibility': before == 'sat' and after == 'unsat',
               'obligations': len(counted), 'oracle_queries': len(queries), 'unknown_obligations': unknown,
               'failed_obligations': failed, 'unary_deletion_obligations': sum(o['kind'] == 'unary' for o in deleted),
               'binary_deletion_obligations': sum(o['kind'] == 'pair' for o in deleted),
               'verified_unsat_deletions': sum(o['status'] == 'unsat' for o in deleted),
               'unsound_deletions': sum(o['status'] == 'sat' for o in deleted), 'joint_information': joint,
               'witnesses': witnesses, 'passed': failed == 0 and unknown == 0 and all(w['retained'] is True for w in witnesses)}
    same(audit['summary'], summary, 'independent per-scope summary')
    next_event = None
    source = row['source']
    if source['event_count'] < len(original['result']['run']['events']):
        old = original['result']['run']['events'][source['event_count']]
        next_event = {'kind': old['kind'], 'literal': [old['side'], old['symbol']],
                      'same_kind_and_literal': old['kind'] == event['kind'] and [old['side'], old['symbol']] == event['literal']}
    learned_analysis = None
    if seed['records']:
        require(event['kind'] != 'terminal', 'this formal learned control must be active')
        stage = event['after']
        standalone = stage['structural_outcome']
        fixed = raw_problem(raw, event['commitments_after'])[2]
        dispositions = []
        for record in seed['records']:
            (left, a), (right, b) = record['pair']
            i, j = names.index(left), names.index(right)
            inconsistent = (i in fixed and fixed[i] != a) or (j in fixed and fixed[j] != b)
            absent = (a, b) not in relation_pairs(standalone['relations'][i][j])
            require(absent, 'parent nogood not covered by standalone outcome')
            dispositions.append({'pair': record['pair'], 'contradicts_actual_literal': inconsistent,
                                 'absent_from_structural_outcome': absent})
        same(stage['closure']['relations'], standalone['relations'], 'learned prefix joint matrix adds nothing this step')
        same(stage['domains'], standalone['domains'], 'learned prefix joint domains add nothing this step')
        learned_analysis = {'id': row['id'], 'literal': event['literal'], 'parent_nogoods': len(seed['records']),
                            'domain_changes': [{'side': name, 'before': seed['domains'][i],
                                'after': stage['domains'][i], 'structural': standalone['domains'][i]}
                                for i, name in enumerate(names) if seed['domains'][i] != stage['domains'][i]],
                            'standalone_and_joint_matrix_identical': True, 'nogood_dispositions': dispositions,
                            'interpretation': 'All observed domain changes are already covered by this standalone structural outcome under the same projected-domain input and actual literal; this is not an ablation from raw input.'}
    return summary, {'id': row['id'], 'archived_next': next_event,
                     'unique_exact_statuses': dict(sorted(statuses.items())),
                     'learned_prefix_analysis': learned_analysis}


def total_summary(rows):
    """Recompute the complete saved aggregate without trusting its passed label."""
    sums = ('new_trials', 'new_commits', 'new_rejections', 'obligations', 'oracle_queries',
            'unknown_obligations', 'failed_obligations', 'unary_deletion_obligations',
            'binary_deletion_obligations', 'verified_unsat_deletions', 'unsound_deletions')
    result = {key: sum(row[key] for row in rows) for key in sums}
    result.update(scopes=len(rows), events=dict(sorted(Counter(row['kind'] for row in rows).items())),
                  before_statuses=dict(sorted(Counter(row['before_status'] for row in rows).items())),
                  after_statuses=dict(sorted(Counter(row['after_status'] for row in rows).items())),
                  final_statuses=dict(sorted(Counter(row['final_status'] for row in rows).items())),
                  lost_extendibility=sum(row['lost_extendibility'] for row in rows),
                  retained_witnesses=sum(w['retained'] is True for row in rows for w in row['witnesses']),
                  joint_information={phase: {kind: sum(item[kind] for row in rows for item in row['joint_information']
                      if item['phase'] == phase) for kind in ('unary', 'binary')} for phase in ('trial', 'after')},
                  passed=all(row['passed'] for row in rows), oracle_feedback=False, complete_new_paths=0,
                  scope='one new event per archived prefix; correlated development replays')
    return result


def review():
    """Read and bind all sources, parent identities, new shards and the final saved check."""
    checked = {}
    manifest, report, formal = (read(bind(reference(ROOT / name), checked)) for name in (MANIFEST, REPORT, CHECK))
    require(len(manifest['source_sha256']) == 334, '334 frozen sources required')
    for name, expected in manifest['source_sha256'].items():
        bind({'path': name, 'sha256': expected}, checked)
    same([report['manifest_sha256'], formal['manifest_sha256'], formal['report_sha256']],
         [checksum(ROOT / MANIFEST), checksum(ROOT / MANIFEST), checksum(ROOT / REPORT)], 'formal report bindings')
    same(formal['source_sha256'], manifest['source_sha256'], 'formal checker source binding')
    same([report['status'], formal['producer_reruns'], formal['exact_solver_reruns']], ['complete', 0, 0], 'complete/no-rerun declaration')
    population = manifest['census']
    same(manifest['census_sha256'], digest(population), 'census hash')
    parents = {name: read(bind(population[name], checked)) for name in
               ('parent_manifest', 'parent_report', 'parent_producer', 'parent_check')}
    same(parents['parent_report']['producer'], population['parent_producer'], 'parent producer reference')
    same([parents['parent_report']['manifest_sha256'], parents['parent_check']['report_sha256']],
         [population['parent_manifest']['sha256'], population['parent_report']['sha256']], 'parent report/check binding')
    original_manifest = read(bind(population['archive_manifest'], checked))
    bind(population['archive_report'], checked)
    producer = read(bind(report['producer'], checked))
    same([producer['manifest_sha256'], producer['status'], producer['oracle_calls_before_checkpoint'], producer['oracle_feedback']],
         [checksum(ROOT / MANIFEST), 'complete', 0, False], 'producer barrier')
    rows, refs = population['scopes'], producer['checkpoints']
    same([len(rows), len(refs), len(report['audits']), producer['scopes']], [36, 36, 36, 36], 'complete scope coverage')
    require(len({row['id'] for row in rows}) == 36 and len({ref['path'] for ref in refs}) == 36, 'unique new scope/shard')
    summaries, details, original_cache, elapsed = [], [], {}, 0.0
    for number, (row, ref, audit) in enumerate(zip(rows, refs, report['audits'])):
        same(row['parent_index'], number, 'original parent order')
        same(row['source'], parents['parent_manifest']['census']['scopes'][number], 'original selected row')
        same(row['parent_shard'], parents['parent_producer']['checkpoints'][number], 'original shard identity')
        old = read(bind(row['parent_shard'], checked))
        same([old['id'], old['input_sha256']], [row['id'], digest(row['source'])], 'old shard identity')
        seed = old['closure']
        same([digest(seed), seed['base']['scope']['scope_sha256']], [row['seed_sha256'], row['scope_sha256']], 'full seed digest')
        saved = read(bind(ref, checked))
        elapsed += saved['producer_seconds']
        source = row['source']
        source_path = bind(source['checkpoint'], checked)
        if source_path not in original_cache:
            original_cache[source_path] = read(source_path)
        source_saved = original_cache[source_path]
        original_record = original_manifest['records'][source['record_index']]
        same([source_saved['manifest_sha256'], source_saved['record_sha256']],
             [population['archive_manifest']['sha256'], digest(original_record)], 'original checkpoint input binding')
        original = source_saved['row']['runs'][source['run_index']]
        same([digest(original['raw_document']), digest(original['result']), digest(original['adapted']),
              digest(original_record['export']['geometry'])],
             [source['raw_sha256'], source['envelope_sha256'], source['adapted_sha256'], source['geometry_sha256']], 'complete original source identities')
        same([seed['base']['scope']['geometry'], seed['base']['scope']['adapted']],
             [original_record['export']['geometry'], original['adapted']], 'parent real geometry')
        summary, detail = review_scope(row, saved, audit, seed, original)
        summaries.append(summary)
        details.append(detail)
        print(canonical({'independent_scope': number + 1, 'id': row['id'], 'checked': True}), flush=True)
    summary = total_summary(summaries)
    same([report['summary'], formal['summary'], report['passed'], formal['passed']],
         [summary, summary, summary['passed'], summary['passed']], 'independent total and formal check')
    same(producer['new_trials'], summary['new_trials'], 'producer trial count')
    require(elapsed <= producer['producer_seconds'] + 1e-6 <= report['total_seconds'] + 2e-6, 'clock nesting')
    for duration in (producer['producer_seconds'], report['total_seconds']):
        require(type(duration) in (int, float) and math.isfinite(duration) and 0 <= duration <= 3600, 'bounded run time')
    retrospective = [row['archived_next'] for row in details if row['archived_next'] is not None]
    learned = [row['learned_prefix_analysis'] for row in details if row['learned_prefix_analysis'] is not None]
    exact_statuses = Counter()
    for row in details:
        exact_statuses.update(row['unique_exact_statuses'])
    for name, expected in checked.items():
        same(checksum(ROOT / name), expected, 'byte drift during independent review')
    return {'version': VERSION, 'script': reference(__file__), 'post_freeze_supplement': True,
            'part_of_334_formal_sources': False, 'source_count': 334,
            'inputs_checked': dict(sorted(checked.items())), 'distinct_bound_files': len(checked),
            'summary': summary, 'scope_details': details, 'learned_prefix_analysis': learned,
            'retrospective_comparison': {'archived_next_events': len(retrospective),
                'same_kind_and_literal': sum(row['same_kind_and_literal'] for row in retrospective),
                'used_for_producer_selection': False},
            'scope_local_unique_exact_statuses': dict(sorted(exact_statuses.items())),
            'producer_runs': 0, 'exact_searches': 0, 'project_module_imports': 0,
            'unsat_trees_reproved': 0, 'formal_saved_check': reference(ROOT / CHECK),
            'scope': 'Independent byte/identity/query/summary/SAT-witness review only; does not replace mathematical proof replay or establish general extendibility.',
            'passed': summary['passed']}


class SupplementalSelfTests(unittest.TestCase):
    """Tiny mechanical checks, with no graph search or producer invocation."""

    def test_json_types(self):
        with self.assertRaises(AssertionError):
            same(True, 1, 'type alias')

    def test_pairs(self):
        self.assertEqual(relation_pairs(1 << 1), {(1, 2)})
        with self.assertRaises(AssertionError):
            relation_pairs(True)

    def test_raw_bridge(self):
        raw = {'sides': ['A'], 'lines': [{'kind': 'bridge', 'left': 'A', 'right': 'A'}]}
        self.assertEqual(raw_problem(raw, {'A': 1}), (['A'], [], {0: 1}))

    def test_deletion_and_literal_filter(self):
        self.assertEqual(deletions(['A'], [[0x8421]], [[0x8420]], {}),
                         [{'kind': 'unary', 'literals': [['A', 1]]}])
        self.assertEqual(deletions(['A'], [[0x8421]], [[0x8420]], {0: 2}), [])

    def test_raw_witness(self):
        self.assertTrue(witness_valid(['A', 'B'], [(0, 1)], {0: 1}, [1, 2]))
        self.assertFalse(witness_valid(['A', 'B'], [(0, 1)], {}, [1, 1]))

    def test_refuses_overwrite(self):
        with tempfile.TemporaryDirectory(dir=ROOT / 'outputs') as directory:
            path = Path(directory) / 'new.json'
            write_new(path, {'a': 1})
            with self.assertRaises(FileExistsError):
                write_new(path, {'a': 2})


def main():
    """Run self-tests or produce one exclusively saved supplemental audit."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--self-test', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.self_test:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(SupplementalSelfTests)
        require(unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful(), 'self-test failed')
        return
    require(args.output is not None and not args.output.exists(), 'supply a new output path')
    result = review()
    write_new(args.output, result)
    print(canonical({'passed': result['passed'], 'source_count': result['source_count'],
                     'bound_files': result['distinct_bound_files'],
                     'retrospective': result['retrospective_comparison']}))


if __name__ == '__main__':
    main()
