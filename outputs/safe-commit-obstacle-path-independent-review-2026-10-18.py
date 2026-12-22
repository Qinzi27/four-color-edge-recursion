"""Independently verify the saved abstract counterexample without any search.

The data stage imports only the standard library. It rebuilds immediate event
predecessors and the input-order scheduler, and replays every SAT witness and
every branch of the stored UNSAT tree against raw edges and literal pins.
The optional structural stage calls the existing independent replay checker
under explicit guards that forbid production and exact-search entry points.
No frozen input, source or result is edited; review reports are created once.
"""

from argparse import ArgumentParser
from collections import Counter
from contextlib import ExitStack
from copy import deepcopy
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys
import time
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
PREFIX = ROOT / 'outputs/safe-commit-obstacle-path-2026-10-18'
PROTOCOL = ROOT / 'outputs/safe-commit-obstacle-path-protocol-2026-10-18.json'


def need(value, message):
    """Keep checks enabled independently of Python optimization flags."""
    if not value:
        raise ValueError(message)


def read(path):
    """Read saved literal artifacts only."""
    content = Path(path).read_bytes()
    return json.loads(gzip.decompress(content) if str(path).endswith('.gz') else content)


def checksum(path):
    """Bind exact bytes of every old mathematical source and artifact."""
    return sha256(Path(path).read_bytes()).hexdigest()


def digest(value):
    """Independently reproduce the declared canonical raw-document hash."""
    return sha256(json.dumps(value, ensure_ascii=False, sort_keys=True,
                             separators=(',', ':')).encode('utf-8')).hexdigest()


def save(path, value):
    """Preserve all prior reviews by exclusive creation."""
    with path.open('x', encoding='utf-8') as stream:
        json.dump(value, stream, ensure_ascii=False, indent=2)
        stream.write('\n')


def graph(raw):
    """Accept only original separator/bridge lines, never derived relations."""
    need(set(raw) == {'sides', 'lines', 'anchors'}, 'unexpected raw constraints')
    sides = raw['sides']
    need(len(sides) == len(set(sides)) and all(type(v) is str for v in sides), 'raw face identities')
    edges = set()
    for line in raw['lines']:
        need(set(line) == {'id', 'left', 'right', 'kind'}, 'raw line fields')
        a, b = line['left'], line['right']
        need(a in sides and b in sides, 'unknown raw line endpoint')
        need(line['kind'] in ('separator', 'bridge'), 'unknown physical line kind')
        if line['kind'] == 'separator':
            need(a != b, 'separator has equal face identities')
            edges.add(tuple(sorted((a, b))))
        else:
            need(a == b, 'bridge has unequal face identities')
    return sides, sorted(edges)


def check_pins(sides, pins):
    """Check literal four-color commitments, including bool rejection."""
    need(all(v in sides and type(c) is int and 1 <= c <= 4 for v, c in pins.items()), 'invalid pin')


def check_exact(document, result):
    """Directly verify SAT or the complete saved UNSAT branch tree."""
    sides, edges = graph(document)
    pins = document['anchors']
    check_pins(sides, pins)
    if result['status'] == 'SAT':
        witness = result['witness']
        need(result['proof'] is None and set(witness) == set(sides), 'SAT proof/identity fields')
        check_pins(sides, witness)
        need(all(witness[v] == c for v, c in pins.items()), 'SAT violates literal premise')
        need(all(witness[a] != witness[b] for a, b in edges), 'SAT violates real edge')
        return {'status': 'SAT', 'witness_checked': True, 'pins': len(pins)}
    need(result['status'] == 'UNSAT' and result['witness'] is None, 'unknown or malformed exact claim')
    pending = [(result['proof'], dict(pins))]
    counts = Counter()
    while pending:
        node, fixed = pending.pop()
        counts['nodes'] += 1
        conflicts = [(a, b) for a, b in edges if a in fixed and b in fixed and fixed[a] == fixed[b]]
        if 'leaf' in node:
            need(set(node) == {'leaf'} and node['leaf'] == 'edge-conflict' and bool(conflicts),
                 'UNSAT leaf lacks a true raw-edge contradiction')
            counts['edge_conflict_leaves'] += 1
            continue
        need(set(node) == {'vertex', 'colors', 'children'} and not conflicts, 'UNSAT branch fields or premature conflict')
        v = node['vertex']
        need(v in sides and v not in fixed, 'UNSAT branch overwrites fixed/unknown vertex')
        forbidden = {fixed[b if a == v else a] for a, b in edges
                     if v in (a, b) and (b if a == v else a) in fixed}
        allowed = [c for c in range(1, 5) if c not in forbidden]
        need(node['colors'] == allowed, 'UNSAT branch allowed colors differ from raw graph')
        need([child['color'] for child in node['children']] == allowed, 'UNSAT omitted/repeated color branch')
        if not allowed:
            counts['empty_domain_leaves'] += 1
        else:
            counts['branch_nodes'] += 1
        for child in node['children']:
            need(set(child) == {'color', 'proof'} and type(child['color']) is int, 'UNSAT child fields')
            pending.append((child['proof'], {**fixed, v: child['color']}))
    need(counts['nodes'] == result['nodes'], 'UNSAT reported node count differs from complete tree')
    return {'status': 'UNSAT', 'pins': len(pins), 'complete_tree_checked': True, **dict(counts)}


def source_bindings():
    """Bind the current 362-source experiment and unchanged original graph."""
    plan = read(PROTOCOL)
    need(len(plan['sources']) == 362 and plan['old_source_count'] == 357, 'source inventory count')
    for name, expected in plan['sources'].items():
        need(checksum(ROOT / name) == expected, 'source drift: ' + name)
    manifest = read(ROOT / 'outputs/quaternary-nogood-ablation-manifest-2026-10-18.json.gz')
    need(all(plan['sources'][name] == value for name, value in manifest['source_sha256'].items()),
         'old source inventory not preserved')
    ref = plan['same_graph_reference']
    need(checksum(ROOT / ref['path']) == ref['sha256'], 'prior construction reference')
    old = read(ROOT / ref['path'])['construction']
    expected = deepcopy(old['before'])
    expected['anchors'] = {}
    expected['sides'] = ['p_' + v for v in old['core_vertices'] if v != 'u1'] + ['p_u1'] + old['core_vertices']
    need(plan['raw'] == expected and digest(expected) == plan['raw_sha256'], 'raw graph/order differ from declared construction')
    need(plan['geometry'] is None and plan['mode_order'] == ['on', 'off']
         and plan['chain_step_limit'] == 15 and plan['maximum_events_per_run'] == 16, 'protocol scope/budgets')
    need(plan['raw']['anchors'] == {}, 'experiment did not start with empty anchors')
    return plan


def stage_state(event):
    """Reconstruct a persistent successor without any propagation calls."""
    stage = event['after']
    return {'document': stage['document'], 'relations': stage['closure']['relations'],
            'domains': stage['domains'], 'status': stage['status'],
            'commitments': event['commitments_after']}


def check_matrix_state(state, raw):
    """Bind raw edges and pins; read domains from the actual saved diagonal."""
    sides = raw['sides']
    need(state['document']['sides'] == sides and state['document']['lines'] == raw['lines'], 'state changed raw graph')
    need(state['document'].get('anchors', {}) == state['commitments'], 'state pins differ from actual commitments')
    matrix = state['relations']
    need(len(matrix) == len(sides) and all(len(row) == len(sides) for row in matrix), 'state matrix dimensions')
    projected = [[c for c in range(1, 5) if matrix[i][i] & (1 << (5 * (c - 1)))] for i in range(len(sides))]
    need(state['domains'] == projected, 'state candidate domain not actual matrix diagonal')
    conflict = any(mask == 0 for row in matrix for mask in row)
    status = 'conflict' if conflict else 'solved' if all(len(d) == 1 for d in projected) else 'underdetermined'
    need(state['status'] == status, 'state status differs from saved matrix')


def data_review():
    """Review literal evidence without importing a single project module."""
    plan = source_bindings()
    raw = plan['raw']
    sides, edges = graph(raw)
    index_path = Path(str(PREFIX) + '-producer-index.json')
    result_path = Path(str(PREFIX) + '-result.json')
    index, output = read(index_path), read(result_path)
    need(index['protocol_sha256'] == output['protocol_sha256'] == checksum(PROTOCOL), 'protocol byte binding')
    need(output['producer_index_sha256'] == checksum(index_path), 'producer index binding')
    need(index['raw_sha256'] == output['raw_sha256'] == digest(raw), 'raw hash binding')
    need([r['mode'] for r in index['records']] == ['on', 'off'], 'producer arm order')
    cache, exact_checked = output['exact_cache'], {}
    for key, entry in cache.items():
        document = entry['raw_document']
        need(document['sides'] == raw['sides'] and document['lines'] == raw['lines'], 'oracle used a different raw graph')
        need(set(document) == {'sides', 'lines', 'anchors'} and digest(document) == key, 'exact cache key/premises')
        exact_checked[key] = check_exact(document, entry['result'])
    need(len(cache) == 17, 'exact cache has unexpected query count')
    modes, used_keys = [], set()
    for ref in index['records']:
        path = ROOT / ref['path']
        need(checksum(path) == ref['sha256'], 'producer byte drift')
        produced = read(path)
        mode = ref['mode']
        need(produced['mode'] == mode and produced['step_limit'] == 15, 'producer mode/budget')
        scope = produced['base']['scope']
        need(scope['original_input'] == raw and scope['commitments'] == {}
             and scope['geometry'] is None and scope['adapted'] is None, 'raw-start abstract scope')
        first, chain = produced['first_step'], produced['chain']
        need(first['parent'] == produced['closure'] and chain['seed_step'] == first, 'seed/closure correspondence')
        need(chain['initial_state'] == stage_state(first), 'chain includes an incorrect seed state')
        need(chain['step_limit'] == 15 and len(chain['events']) == 15, 'continuation budget/count')
        initial = {'document': first['parent']['base']['document'],
                   'relations': first['parent']['closure']['relations'],
                   'domains': first['parent']['domains'], 'status': first['parent']['status'],
                   'commitments': first['commitments_before']}
        current = initial
        rows, first_loss = [], None
        saved_row = next(row for row in output['rows'] if row['mode'] == mode)
        for ordinal, event in enumerate([first] + chain['events'], 1):
            check_matrix_state(current, raw)
            need(event['kind'] == 'commit' and event['commitments_before'] == current['commitments'], 'event predecessor/kind')
            if ordinal > 1:
                need(event['index'] == ordinal - 2, 'chain event index')
            selected = next(i for i, domain in enumerate(current['domains']) if len(domain) > 1)
            domain = current['domains'][selected]
            literal = [sides[selected], min(domain)]
            expected_selection = {'side': selected, 'selection_group': 'input-order',
                                  'schedule': 'first-unresolved-input-order-v1',
                                  'reason': 'first-unresolved-input-side', 'side_id': sides[selected],
                                  'candidate_order': domain}
            need(event['selection'] == expected_selection and event['literal'] == literal, 'not actual first-unresolved/min-color selection')
            need(event['after'] == event['trial'] and event['trial']['status'] == 'underdetermined'
                 and event['extension_claim'] == 'inconclusive', 'trial/commit evidence differs')
            new_pins = {**current['commitments'], literal[0]: literal[1]}
            need(literal[0] not in current['commitments'] and event['commitments_after'] == new_pins, 'actual commitment delta')
            before_document = {**raw, 'anchors': current['commitments']}
            after_document = {**raw, 'anchors': new_pins}
            before_key, after_key = digest(before_document), digest(after_document)
            need(before_key in cache and after_key in cache, 'missing full actual-prefix query')
            used_keys.update((before_key, after_key))
            before_status, after_status = exact_checked[before_key]['status'], exact_checked[after_key]['status']
            lost = before_status == 'SAT' and after_status == 'UNSAT'
            row = {'ordinal': ordinal, 'literal': literal, 'kind': event['kind'],
                   'before_query': before_key, 'after_query': after_key, 'candidate_domain': domain,
                   'trial_status': event['trial']['status'], 'extension_claim': event['extension_claim'],
                   'lost_extendibility': lost}
            need(saved_row['events'][ordinal - 1] == row, 'summary event differs from raw evidence')
            if lost and first_loss is None:
                first_loss = row
            rows.append({**row, 'before_status': before_status, 'after_status': after_status})
            current = stage_state(event)
        check_matrix_state(current, raw)
        need(current == chain['final_state'], 'final state not last actual event')
        need(chain['stop_reason'] == 'step-limit-exhausted' and current['status'] == 'underdetermined', 'truncated run incorrectly classified')
        need(first_loss == saved_row['first_lost_extendibility'], 'first loss summary differs')
        need(first_loss is not None and first_loss['ordinal'] == 16 and first_loss['literal'] == ['p_u1', 1], 'unexpected first loss')
        need(all(row['after_status'] == 'SAT' for row in rows[:15]), 'earlier prefix was not extendible')
        need(len(produced['probes']) == (32 if mode == 'on' else 0), 'pair probing mode')
        need(all(probe['status'] == 'inconclusive' for probe in produced['probes']), 'unexpected learned pair')
        modes.append({'mode': mode, 'events_checked': len(rows), 'initial_anchors': {},
                      'first_lost_extendibility': first_loss, 'first_15_after_status': ['SAT'] * 15,
                      'actual_events': rows, 'probes': len(produced['probes']), 'learned': 0,
                      'final_status': current['status'], 'stop_reason': chain['stop_reason']})
    need(used_keys == set(cache), 'unused or omitted exact cache query')
    report = {'passed': True, 'review_script_sha256': checksum(Path(__file__)),
              'protocol_sha256': checksum(PROTOCOL), 'result_sha256': checksum(result_path),
              'producer_index_sha256': checksum(index_path), 'source_hashes_checked': 362,
              'raw_vertices': len(sides), 'raw_simple_edges': len(edges),
              'unique_exact_queries_checked': len(exact_checked),
              'exact_status_counts': dict(Counter(v['status'] for v in exact_checked.values())),
              'exact_details': exact_checked, 'modes': modes,
              'independent_scheduler': 'first unresolved raw input identity; minimum actual diagonal candidate',
              'initialization_anchors_empty': True, 'first_event_counted_once_per_arm': True,
              'producer_calls': 0, 'exact_search_calls': 0, 'project_module_imports': 0,
              'structural_replay': 'Separate optional structural stage; this report verifies raw path, matrices, selections and exact evidence, not all nested propagation traces.',
              'scope': 'Current abstract input-order schedule on one adversarial development graph; 16-step prefix only, no geometric mother-peer history or terminal algorithm outcome.',
              'temporal_barrier': 'Execution source inspected: both producer files and index precede query loop. Saved hashes bind artifacts; chronology is not reconstructed from hashes alone.'}
    save(Path(str(PREFIX) + '-independent-review.json'), report)
    print(json.dumps({k: report[k] for k in ('passed', 'source_hashes_checked', 'raw_vertices', 'raw_simple_edges', 'exact_status_counts')}, ensure_ascii=False))


def structural_review():
    """Replay both complete structural certificates while forbidding producers."""
    plan = source_bindings()
    from scripts.check_quaternary_nogood_ablation import audit_ablation
    forbidden = [
        'scripts.quaternary_nogood_ablation.solve_ablation',
        'scripts.quaternary_nogood_step.take_low_color_step',
        'scripts.quaternary_nogood_chain.continue_low_color_chain',
        'scripts.quaternary_triangle_saturation_low_color.solve_triangle_saturation',
        'scripts.quaternary_triangle_saturation_owned_contacts.propagate_owned_contacts',
        'scripts.quaternary_history_nogoods.prepare_history_base',
        'scripts.quaternary_history_nogoods.probe_history_pair',
        'scripts.quaternary_history_nogoods.propagate_history_nogoods',
        'scripts.exact_extendibility_oracle.solve_exact',
        'fourcolor.relation_names.relation_closure',
    ]
    index = read(Path(str(PREFIX) + '-producer-index.json'))
    checked = []
    with ExitStack() as guards:
        for name in forbidden:
            guards.enter_context(patch(name, side_effect=RuntimeError('Forbidden producer/search: ' + name)))
        for ref in index['records']:
            path = ROOT / ref['path']
            need(checksum(path) == ref['sha256'], 'structural producer byte drift')
            started = time.perf_counter()
            verdict = audit_ablation(read(path), plan['raw'])
            checked.append({'mode': ref['mode'], 'seconds': time.perf_counter() - started,
                            'sha256': ref['sha256'], 'replay': verdict})
            print(json.dumps({'structural_replay': ref['mode'], 'passed': verdict['passed'],
                              'seconds': checked[-1]['seconds']}), flush=True)
    report = {'passed': all(item['replay']['passed'] for item in checked),
              'review_script_sha256': checksum(Path(__file__)), 'protocol_sha256': checksum(PROTOCOL),
              'source_hashes_checked': 362, 'guarded_entry_points': forbidden, 'records': checked,
              'producer_calls': 0, 'exact_search_calls': 0,
              'scope': 'Complete existing independent structural replay; shared schema and rule-certificate libraries are retained.'}
    save(Path(str(PREFIX) + '-structural-review.json'), report)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('stage', choices=['data', 'structural'])
    args = parser.parse_args()
    {'data': data_review, 'structural': structural_review}[args.stage]()
