"""Freeze, run and independently audit a small scoped binary-nogood census.

All structural probes finish and their complete evidence is written before the
first raw-edge assignment enumeration. Saved checking never reruns a producer.
The census concerns abstract physical-contact constraints, not reachable states
of the low-color production algorithm or geometric construction histories.
"""

from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from datetime import datetime, timezone
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import gzip
import json
import math
import platform
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts import quaternary_scoped_nogoods as core
from scripts.check_quaternary_triangle_saturation import audit_saturation_contacts

VERSION = 'quaternary-scoped-nogoods-finite-audit-v1'
PROTOCOL = 'docs/QUATERNARY_SCOPED_NOGOODS_PROTOCOL-2026-10-04.md'
PARENT = 'outputs/quaternary-workflow-compare-manifest-2026-10-04.json.gz'
NEW_SOURCES = ('scripts/quaternary_scoped_nogoods.py',
               'tests/test_quaternary_scoped_nogoods.py',
               'scripts/validate_quaternary_scoped_nogoods.py',
               'tests/test_validate_quaternary_scoped_nogoods.py', PROTOCOL)
RESOURCES = {'whole_soft_seconds': 1200, 'scope_soft_seconds': 120,
             'max_vertices': 7, 'max_pairs_per_scope': 336,
             'max_assignments_per_scope': 16384,
             'deadline_checks': 'between calls; no hard interruption of an individual call'}
SCOPE = ('All labeled simple graphs on 1..4 ordered vertices, then rim-3/4/5 '
         'bipyramids and three rim-3 bipyramids with one distinct rim edge removed. '
         'Each raw graph has empty, actual v0=1, and temporary v0=1 scopes. '
         'No graph or color quotient; no randomness; no production histories. '
         'Every matrix-allowed pair of unresolved sides is structurally probed. '
         'Raw-edge exhaustive auditing starts only after the complete producer index is saved.')


def require(condition, message):
    """Keep all contract checks active under Python optimization."""
    if not condition:
        raise AssertionError(message)


def canonical(value):
    """Serialize literal JSON strictly, so bool and int do not compare equal."""
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(',', ':'), allow_nan=False)


def same(actual, expected, message):
    """Compare the complete scientific value without Python bool/int aliases."""
    require(canonical(actual) == canonical(expected), message)


def duration(value, maximum, label):
    """Reject nonfinite/typed clock labels and enforce declared soft bounds."""
    require(type(value) in (int, float) and math.isfinite(value)
            and 0 <= value <= maximum, label + ' invalid or beyond declared bound')


def digest(value):
    """Hash semantic JSON separately from artifact bytes."""
    return sha256(canonical(value).encode('utf-8')).hexdigest()


def checksum(path):
    """Bind exact source/report bytes; never normalize old line endings."""
    return sha256(Path(path).read_bytes()).hexdigest()


def read_report(path):
    """Read portable JSON or deterministic-gzip JSON."""
    path = Path(path)
    data = path.read_bytes()
    return json.loads((gzip.decompress(data) if path.suffix == '.gz' else data).decode('utf-8'))


def write_new(path, value):
    """Exclusively create a complete artifact; never replace an existing file."""
    path = Path(path)
    data = (canonical(value) + '\n').encode('utf-8')
    if path.suffix == '.gz':
        data = gzip.compress(data, mtime=0)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as handle:
        handle.write(data)


def reference(path):
    """Record a repository-relative reference with its actual byte digest."""
    path = Path(path).resolve()
    return {'path': path.relative_to(ROOT.resolve()).as_posix(), 'sha256': checksum(path)}


def bound_reference(ref):
    """Reject path escape and byte changes before exposing saved evidence."""
    require(isinstance(ref, dict) and set(ref) == {'path', 'sha256'}, 'reference fields')
    path = (ROOT / ref['path']).resolve()
    path.relative_to(ROOT.resolve())
    same(checksum(path), ref['sha256'], 'artifact byte binding')
    return read_report(path)


def sources():
    """Verify all 315 frozen ancestors and add only these five new sources."""
    old = read_report(ROOT / PARENT)['source_sha256']
    require(len(old) == 315, 'expected 315 frozen ancestor sources')
    for name, expected in old.items():
        same(checksum(ROOT / name), expected, 'frozen ancestor changed: ' + name)
    require(not set(old).intersection(NEW_SOURCES), 'new source duplicates ancestor')
    result = {**old, **{name: checksum(ROOT / name) for name in NEW_SOURCES}}
    require(len(result) == 320, 'expected 320 frozen sources')
    return result


def make_document(n, edges):
    """Build physical separators only, with identifiers distinct from colors."""
    sides = ['v' + str(i) for i in range(n)]
    return {'sides': sides, 'lines': [
        {'id': 'e' + str(i), 'left': sides[a], 'right': sides[b], 'kind': 'separator'}
        for i, (a, b) in enumerate(edges)]}


def census():
    """Enumerate exactly 81 labeled graphs and 243 role-separated scopes."""
    graphs = []
    for n in range(1, 5):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            chosen = [edge for k, edge in enumerate(edges) if mask & (1 << k)]
            graphs.append(('simple-n%d-mask%02d' % (n, mask), 'all-labeled-simple-1-to-4',
                           make_document(n, chosen)))
    for rim in (3, 4, 5):
        ring = [(2 + i, 2 + ((i + 1) % rim)) for i in range(rim)]
        spokes = [(apex, 2 + i) for apex in (0, 1) for i in range(rim)]
        variants = [(None, ring)]
        if rim == 3:
            variants += [(i, [edge for j, edge in enumerate(ring) if i != j]) for i in range(3)]
        for missing, kept in variants:
            key = 'bipyramid-rim%d' % rim + ('' if missing is None else '-missing-rim%d' % missing)
            graphs.append((key, 'bipyramid' if missing is None else 'bipyramid-rim-deletion',
                           make_document(rim + 2, spokes + kept)))
    result = []
    for graph_id, family, document in graphs:
        for role in ('empty', 'commit', 'assume'):
            result.append({'id': graph_id + '-' + role, 'graph_id': graph_id, 'family': family,
                           'role': role, 'document': deepcopy(document),
                           'commitments': {'v0': 1} if role == 'commit' else {},
                           'assumptions': {'v0': 1} if role == 'assume' else {}})
    require(len(graphs) == 81 and len(result) == 243, 'census size')
    return result


def declared_counts(rows):
    """Describe the frozen population without running any inference."""
    return {'graphs': len({row['graph_id'] for row in rows}), 'scopes': len(rows),
            'families': dict(sorted(Counter(row['family'] for row in rows).items())),
            'max_vertices': max(len(row['document']['sides']) for row in rows),
            'assignment_candidates': sum(4 ** len(row['document']['sides']) for row in rows)}


def environment():
    """Disclose runtime without private machine paths."""
    return {'python': platform.python_version(), 'implementation': platform.python_implementation(),
            'system': platform.system(), 'machine': platform.machine(), 'timer': 'time.perf_counter'}


def prepare(path):
    """Freeze the explicit census, resources and code before formal calls."""
    require(not Path(path).exists(), 'manifest exists')
    rows, frozen = census(), sources()
    result = {'schema_version': 1, 'version': VERSION, 'source_sha256': frozen,
              'parent_manifest_sha256': checksum(ROOT / PARENT), 'census': rows,
              'census_sha256': digest(rows), 'counts': declared_counts(rows),
              'resources': RESOURCES, 'scope': SCOPE, 'environment': environment(),
              'formal_producer_calls_before_freeze': 0, 'oracle_feedback': False,
              'created_at_utc': datetime.now(timezone.utc).isoformat()}
    same(frozen, sources(), 'source drift during preparation')
    write_new(path, result)
    return result['counts']


def bound_manifest(path):
    """Recompute every declaration and code binding before run or saved check."""
    value = read_report(path)
    same([value['schema_version'], value['version']], [1, VERSION], 'manifest version')
    same(value['source_sha256'], sources(), 'source drift')
    same(value['parent_manifest_sha256'], checksum(ROOT / PARENT), 'parent bytes')
    rows = census()
    same(value['census'], rows, 'declared census')
    same([value['census_sha256'], value['counts']], [digest(rows), declared_counts(rows)], 'census metadata')
    same([value['resources'], value['scope'], value['environment']],
         [RESOURCES, SCOPE, environment()], 'formal contract')
    same([value['formal_producer_calls_before_freeze'], value['oracle_feedback']], [0, False], 'freeze order')
    return value


def row_scope(row):
    """Keep actual commitments and temporary assumptions in separate slots."""
    return core.make_scope(row['document'], row['commitments'], row['assumptions'])


def independent_pairs(base):
    """Enumerate every allowed binary candidate without asking an oracle."""
    outcome, sides = base['outcome'], base['document']['sides']
    result = []
    if outcome['status'] == 'conflict':
        return result
    for i, j in combinations(range(len(sides)), 2):
        if sides[i] in base['document'].get('anchors', {}) or sides[j] in base['document'].get('anchors', {}):
            continue
        if len(outcome['domains'][i]) < 2 or len(outcome['domains'][j]) < 2:
            continue
        for a in outcome['domains'][i]:
            for b in outcome['domains'][j]:
                if outcome['relations'][i][j] & (1 << (4 * (a - 1) + b - 1)):
                    result.append([[sides[i], a], [sides[j], b]])
    return result


def nested_outcomes(value):
    """Visit each saved closure projection, including every nested old round."""
    if isinstance(value, dict):
        if {'side_order', 'domains', 'relations'}.issubset(value):
            yield value
        for child in value.values():
            yield from nested_outcomes(child)
    elif isinstance(value, list):
        for child in value:
            yield from nested_outcomes(child)


def preserve(assignments, sides, outcome):
    """Check literal complete assignments against every saved binary relation."""
    same(outcome['side_order'], sides, 'nested side order')
    if outcome.get('status') == 'conflict':
        require(not assignments, 'structural conflict has a legal complete assignment')
    for colors in assignments:
        require(all(c in outcome['domains'][i] for i, c in enumerate(colors)), 'legal unary assignment deleted')
        require(all(outcome['relations'][i][j] & (1 << (4 * (a - 1) + b - 1))
                    for i, a in enumerate(colors) for j, b in enumerate(colors)),
                'legal binary assignment deleted')


def raw_assignments(row):
    """Exhaustively solve only original separators and explicit color premises.

    This independent logic does not read producer domains, relations, learned
    equalities, certificates, or oracle-selected targets. Bridge/point records
    create no inequality. The formal census has physical separators only.
    """
    document = row['document']
    sides = document['sides']
    index = {side: i for i, side in enumerate(sides)}
    anchors = dict(document.get('anchors', {}))
    for premises in (row['commitments'], row['assumptions']):
        for side, color in premises.items():
            require(side not in anchors or anchors[side] == color, 'conflicting explicit premise')
            anchors[side] = color
    edges = [(index[line['left']], index[line['right']]) for line in document['lines']
             if line['kind'] == 'separator']
    return [colors for colors in product(range(1, 5), repeat=len(sides))
            if all(colors[index[side]] == color for side, color in anchors.items())
            and all(colors[i] != colors[j] for i, j in edges)]


def verify_scope_row(row, saved):
    """Replay structural evidence and independently audit all legal assignments."""
    require(set(saved) == {'id', 'input_sha256', 'base', 'pairs', 'probes', 'overlay', 'producer_seconds'}, 'scope record fields')
    same([saved['id'], saved['input_sha256']], [row['id'], digest(row)], 'scope input binding')
    duration(saved['producer_seconds'], RESOURCES['scope_soft_seconds'], 'scope duration')
    base = saved['base']
    same(base['scope'], row_scope(row), 'base scope binding')
    require(set(base) == {'version', 'scope', 'document', 'outcome'}, 'base fields')
    same(base['version'], core.BASE_VERSION, 'base version')
    expected_document = deepcopy(row['document'])
    expected_document.pop('different_names', None)
    for premises in (row['commitments'], row['assumptions']):
        if premises:
            expected_document.setdefault('anchors', {}).update(premises)
    same(base['document'], expected_document, 'complete explicit premise reconstruction')
    audit_saturation_contacts(base['document'], base['outcome'])
    expected_pairs = independent_pairs(base)
    same(saved['pairs'], expected_pairs, 'complete independent pair census')
    same(len(saved['probes']), len(expected_pairs), 'probe coverage')
    assignments, sides = raw_assignments(row), row['document']['sides']
    index = {side: i for i, side in enumerate(sides)}
    base_rounds = list(nested_outcomes(base['outcome']))
    for outcome in base_rounds:
        preserve(assignments, sides, outcome)
    learned, audits, trial_round_count = [], [], 0
    for pair, record in zip(expected_pairs, saved['probes']):
        same(record['base'], base, 'probe complete base binding')
        same(record['pair'], pair, 'probe pair ordering')
        checked = core.verify_probe(record, base['scope'])
        require(checked['passed'] is True, 'probe independent checker failed')
        support = [colors for colors in assignments
                   if all(colors[index[side]] == color for side, color in pair)]
        rounds = list(nested_outcomes(record['trial_outcome']))
        trial_round_count += len(rounds)
        for outcome in rounds:
            preserve(support, sides, outcome)
        if record['status'] == 'learned':
            require(not support, 'learned nogood deletes a legal assignment')
            learned.append(record)
        else:
            same(record['status'], 'inconclusive', 'unknown probe status')
        audits.append({'pair': pair, 'status': record['status'], 'support_count': len(support),
                       'nested_outcomes_checked': len(rounds)})
    # Independently rebuild exact deletions. A no-op overlay would preserve all
    # solutions too, so preservation alone cannot establish correct application.
    relations, clauses = deepcopy(base['outcome']['relations']), []
    for record in learned:
        (left, a), (right, b) = record['pair']
        i, j = index[left], index[right]
        forward, backward = 2 ** (4 * (a - 1) + b - 1), 2 ** (4 * (b - 1) + a - 1)
        require(relations[i][j] & forward and relations[j][i] & backward, 'learned pair was not newly allowed')
        relations[i][j] -= forward
        relations[j][i] -= backward
        clauses.append({'pair': record['pair'], 'proof_sha256': digest(record)})
    expected_overlay = {'version': core.OVERLAY_VERSION, 'scope': base['scope'],
                        'base_sha256': digest(base), 'side_order': sides,
                        'domains': base['outcome']['domains'], 'relations': relations,
                        'clauses': clauses}
    same(saved['overlay'], expected_overlay, 'complete certified overlay')
    preserve(assignments, sides, saved['overlay'])
    return {'id': row['id'], 'assignment_candidates': 4 ** len(sides),
            'legal_assignments': len(assignments), 'base_status': base['outcome']['status'],
            'base_nested_outcomes_checked': len(base_rounds),
            'trial_nested_outcomes_checked': trial_round_count, 'pairs': audits,
            'learned': len(learned), 'passed': True}


def summarize(audits):
    """Separate detected conflicts from unsupported but inconclusive probes."""
    pairs = [pair for row in audits for pair in row['pairs']]
    return {'scopes': len(audits), 'pairs': len(pairs),
            'learned': sum(pair['status'] == 'learned' for pair in pairs),
            'inconclusive_supported': sum(pair['status'] == 'inconclusive' and pair['support_count'] > 0 for pair in pairs),
            'inconclusive_unsupported': sum(pair['status'] == 'inconclusive' and pair['support_count'] == 0 for pair in pairs),
            'scopes_with_learning': sum(row['learned'] > 0 for row in audits),
            'assignment_candidates': sum(row['assignment_candidates'] for row in audits),
            'legal_assignments': sum(row['legal_assignments'] for row in audits),
            'nested_outcomes_checked': sum(row['base_nested_outcomes_checked'] + row['trial_nested_outcomes_checked'] for row in audits),
            'base_statuses': dict(sorted(Counter(row['base_status'] for row in audits).items())),
            'oracle_feedback': False, 'production_color_commits': 0,
            'structural_propagator_calls': len(audits) + len(pairs),
            'offline_raw_assignment_enumerations': len(audits), 'legal_assignment_deletions': 0}


def execute(manifest_path, report_path):
    """Finish and save every structural probe before any exhaustive audit."""
    manifest, report_path = bound_manifest(manifest_path), Path(report_path)
    require(not report_path.exists(), 'report exists')
    producer_path = report_path.with_name(report_path.name + '.producer.json.gz')
    checkpoint_dir = report_path.with_name(report_path.name + '.producer')
    require(not producer_path.exists() and not checkpoint_dir.exists(), 'producer outputs exist')
    started, refs = time.perf_counter(), []
    checkpoint_dir.mkdir(parents=True)
    def deadline(scope_started):
        """Soft limits are checked between calls, never represented as UNSAT."""
        require(time.perf_counter() - started <= RESOURCES['whole_soft_seconds'], 'whole resource limit: incomplete')
        require(time.perf_counter() - scope_started <= RESOURCES['scope_soft_seconds'], 'scope resource limit: incomplete')
    try:
        for number, row in enumerate(manifest['census']):
            scope_started = time.perf_counter()
            deadline(scope_started)
            base = core.prepare_scope(row_scope(row))
            pairs = core.candidate_pairs(base)
            same(pairs, independent_pairs(base), 'producer deterministic pair population')
            require(len(pairs) <= RESOURCES['max_pairs_per_scope'], 'pair resource bound')
            probes = []
            for pair in pairs:
                deadline(scope_started)
                probes.append(core.probe_pair(base, pair))
            overlay = core.apply_nogoods(base, [record for record in probes if record['status'] == 'learned'])
            deadline(scope_started)
            saved = {'id': row['id'], 'input_sha256': digest(row), 'base': base, 'pairs': pairs,
                     'probes': probes, 'overlay': overlay,
                     'producer_seconds': time.perf_counter() - scope_started}
            path = checkpoint_dir / ('%04d.json.gz' % number)
            write_new(path, saved)
            refs.append(reference(path))
            print(canonical({'producer_scope': number + 1, 'total': len(manifest['census']),
                             'pairs': len(pairs), 'learned': len(overlay['clauses'])}), flush=True)
        same(manifest['source_sha256'], sources(), 'source drift during producer pass')
        producer = {'version': VERSION, 'manifest_sha256': checksum(manifest_path),
                    'status': 'complete', 'checkpoints': refs, 'scopes': len(refs),
                    'raw_assignment_enumerations_before_checkpoint': 0,
                    'oracle_feedback': False, 'producer_seconds': time.perf_counter() - started}
        write_new(producer_path, producer)
        # Publication precedes even the first raw assignment enumeration.
        audits = []
        for row, ref in zip(manifest['census'], refs):
            scope_started = time.perf_counter()
            deadline(scope_started)
            audits.append(verify_scope_row(row, bound_reference(ref)))
            deadline(scope_started)
        result = {'version': VERSION, 'manifest_sha256': checksum(manifest_path),
                  'producer': reference(producer_path), 'status': 'complete', 'passed': True,
                  'audits': audits, 'summary': summarize(audits),
                  'total_seconds': time.perf_counter() - started}
        same(manifest['source_sha256'], sources(), 'source drift during independent audit')
        write_new(report_path, result)
        return result['summary']
    except Exception as error:
        # Partial checkpoints remain inspectable; no missing work is labelled a
        # passed rule, UNSAT result, or a completed finite experiment.
        write_new(report_path, {'version': VERSION, 'manifest_sha256': checksum(manifest_path),
                  'status': 'incomplete', 'passed': False, 'completed_producer_scopes': len(refs),
                  'checkpoints': refs, 'reason': type(error).__name__ + ': ' + str(error)})
        raise


def check(manifest_path, report_path, output_path):
    """Reopen full proofs and repeat exhaustive audits without producer execution."""
    require(not Path(output_path).exists(), 'check report exists')
    manifest, report = bound_manifest(manifest_path), read_report(report_path)
    same([report['version'], report['manifest_sha256'], report['status']],
         [VERSION, checksum(manifest_path), 'complete'], 'completed report binding')
    require(report['passed'] is True, 'report incomplete')
    producer = bound_reference(report['producer'])
    same([producer['version'], producer['manifest_sha256'], producer['status'], producer['scopes'],
          producer['raw_assignment_enumerations_before_checkpoint'], producer['oracle_feedback']],
         [VERSION, checksum(manifest_path), 'complete', len(manifest['census']), 0, False], 'producer barrier')
    refs = producer['checkpoints']
    same(len(refs), len(manifest['census']), 'saved scope coverage')
    require(len({ref['path'] for ref in refs}) == len(refs), 'duplicate checkpoint')
    saved_rows = [bound_reference(ref) for ref in refs]
    duration(producer['producer_seconds'], RESOURCES['whole_soft_seconds'], 'producer duration')
    duration(report['total_seconds'], RESOURCES['whole_soft_seconds'], 'whole duration')
    require(sum(row['producer_seconds'] for row in saved_rows) <= producer['producer_seconds'] + 1e-6,
            'scope durations exceed whole producer duration')
    require(producer['producer_seconds'] <= report['total_seconds'] + 1e-6,
            'producer duration exceeds whole duration')
    audits = [verify_scope_row(row, saved) for row, saved in zip(manifest['census'], saved_rows)]
    same(report['audits'], audits, 'full independent scope audit')
    same(report['summary'], summarize(audits), 'recomputed summary')
    result = {'version': VERSION, 'manifest_sha256': checksum(manifest_path),
              'report_sha256': checksum(report_path), 'producer_sha256': report['producer']['sha256'],
              'source_sha256': manifest['source_sha256'], 'passed': True,
              'summary': summarize(audits), 'producer_reruns': 0,
              'raw_assignment_audit': 'exhaustive original separators plus explicit premises'}
    write_new(output_path, result)
    return result


def main():
    """Expose separate freeze, produce/audit, and saved-only verification stages."""
    parser = ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    prep = commands.add_parser('prepare')
    prep.add_argument('--output', type=Path, required=True)
    run = commands.add_parser('run')
    run.add_argument('--manifest', type=Path, required=True)
    run.add_argument('--output', type=Path, required=True)
    saved = commands.add_parser('check')
    saved.add_argument('--manifest', type=Path, required=True)
    saved.add_argument('--report', type=Path, required=True)
    saved.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if args.command == 'prepare':
        result = prepare(args.output)
    elif args.command == 'run':
        result = execute(args.manifest, args.output)
    else:
        result = check(args.manifest, args.report, args.output)
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
