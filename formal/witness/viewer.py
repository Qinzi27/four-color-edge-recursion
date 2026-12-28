"""Check the offline viewer against the two pinned archives, using Python 3.10+.

Run python3 -B -O formal/witness/viewer.py from the repository root.
The check covers the embedded data, not the browser renderer. Both the HTML
and each compressed or expanded input are limited to 16 MiB. No files are
written and no source outside this standalone witness directory is imported.
"""
from base64 import b64decode
from collections import Counter
from gzip import GzipFile
from hashlib import sha256
from html.parser import HTMLParser
from io import BytesIO
import json
from time import process_time

from replay import (FAMILY, FIXED, OUT, board, cases, check_cases, cuts,
                    pins, read, require, size, trace, unique)

LIMIT = 16 * 1024**2
HTML = OUT.parent / 'docs' / 'WideProof.html'


class Payload(HTMLParser):
    """Read only the unique inert data script, never execute a script."""
    def __init__(self):
        super().__init__()
        self.active = False
        self.parts = None

    def handle_starttag(self, tag, attrs):
        if ('id', 'payload') in attrs:
            require(self.parts is None and tag == 'script', 'ambiguous payload')
            require(unique(attrs).get('type') == 'application/octet-stream', 'script type')
            self.parts = []
            self.active = True

    def handle_data(self, data):
        if self.active:
            self.parts.append(data)

    def handle_endtag(self, tag):
        if tag == 'script':
            self.active = False


def embedded(html):
    """Decode the HTML payload and bound expansion before parsing any JSON."""
    require(len(html) <= LIMIT, 'HTML size')
    reader = Payload()
    reader.feed(html.decode('utf-8'))
    reader.close()
    require(reader.parts and not reader.active, 'incomplete data script')
    packed = b64decode(''.join(reader.parts), validate=True)
    with GzipFile(fileobj=BytesIO(packed), mode='rb') as stream:
        raw = stream.read(LIMIT + 1)
    require(len(raw) <= LIMIT, 'payload size')
    return raw


def rebuild():
    """Recover all traces and release representatives from the two archives."""
    for kind in ('resolution', 'wide'):
        path = OUT / f'odd-formal-{kind}-2026-12-28-r1.json.gz'
        require(path.stat().st_size <= LIMIT, 'archive size')
    proofs, answers = read('resolution'), read('wide')
    fixed = {f'{j}-{m}x{n}': (n, j, m) for (n, j), heights in FIXED.items()
             for m in heights}
    tasks = {key+'/'+part for key in FAMILY for part in ('A', 'D', 'DZ')}
    tasks.update(('three18/returnA', 'three18/returnD'))
    require(set(proofs) == set(fixed) | tasks, 'proof list')
    require(set(answers) == set(fixed) | set(FAMILY), 'answer list')

    total, releases, traces = Counter(), {}, {}
    for key, (n, j, m) in fixed.items():
        rows = proofs[key]['input']['rows']
        board(rows, n, j, m, size(n, j, m))
        trace(proofs[key], rows, '2'*n, '2'*n)
        check_cases(rows, pins(rows), [], answers[key], total)
        releases[key] = [rows, [], answers[key]]

    for key, spec in FAMILY.items():
        a, d, z = cuts(key, proofs, answers[key]['reject'], spec)
        sections = answers[key]['fills']
        seen = set()
        for label, rows, eligible, loops in cases(a, d, z, 2 if key.startswith('comb') else 1):
            require(label not in seen, 'duplicate representative')
            seen.add(label)
            check_cases(rows, eligible, loops, sections[label], total)
            # The viewer serializes fixed pins in string order and family
            # pins in numerical order. JSON object keys decode to strings.
            fills = {p: sections[label][str(p)] for p in eligible}
            releases[key+'/'+label] = [rows, [list(pair) for pair in loops], fills]
        require(seen == set(sections), 'representative list')

    for key, obj in proofs.items():
        steps = [[v, i, refs, obj['clauses'][i]] for v, i, refs in obj['steps']]
        traces[key] = [obj['input'], steps]
    require(len(traces) == 45 and sum(len(t[1]) for t in traces.values()) == 26801,
            'trace coverage')
    require(len(releases) == 64 and total == dict(fillings=4559, seams=1122),
            'release coverage')
    return dict(trace=traces, releases=releases)


def main():
    """Require both structural and byte-for-byte equality after decompression."""
    start = process_time()
    with HTML.open('rb') as source:
        raw = embedded(source.read(LIMIT + 1))
    model = rebuild()
    expected = json.dumps(model, sort_keys=True, separators=(',', ':')).encode('ascii')
    require(len(expected) <= LIMIT, 'expected payload size')
    # Normalize only the integer keys introduced for ordering, independently
    # of the serialization used for the exact byte comparison below.
    for entry in model['releases'].values():
        entry[2] = {str(pin): rows for pin, rows in entry[2].items()}
    require(json.loads(raw, object_pairs_hook=unique) == model, 'viewer contents')
    require(raw == expected, 'viewer bytes')
    require(process_time()-start < 120, 'time limit')
    print('Viewer data verified', len(raw), 'bytes', sha256(raw).hexdigest())


if __name__ == '__main__':
    main()
