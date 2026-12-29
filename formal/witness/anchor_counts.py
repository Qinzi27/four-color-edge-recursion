"""Recompute the count ranges and endpoint arithmetic without a board oracle."""
from ast import literal_eval
from pathlib import Path

DOC = Path(__file__).resolve().parents[1] / "ANCHOR_TESTS18.md"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def ranges(old):
    """Enumerate possible lengths independently of the quotient formula."""
    ends = [(1, 6), (8, 7)] if old else [(1, 6), (8, 8), (10, 9)]
    # Reducing each end to its minimum only relaxes the necessary bound.
    out = {}
    for e in range(1, 7):
        cost = 32-3*e
        for a, p in ends:
            for b, q in ends:
                for n in range(128):
                    m = a+b+n
                    if m < 23 or m % 2 == 0 or cost < p+q:
                        continue
                    budget = cost-p-q
                    if 2*n <= 7*budget+14:
                        out.setdefault(m, set()).add(e)
                    if 3*n <= 19*budget+48:
                        require(m <= (127 if old else 125), "late cutoff")
                    if not old and n <= 16+4*budget+7*(budget//3):
                        require(m+19*e <= 140, "residue cutoff")
    out[127 if old else 121] = set(range(1, 7))
    return out


def interval(table, bound, last, m):
    """Compare actual ranges with the integer formula, including both endpoints."""
    observed = table.get(m, set())
    count = 6 if m == last else max(0, (bound-2*m)//21)
    require(observed == set(range(1, 1+count)), f"excess mismatch at {m}")
    require(all(36*m+2-3*(12*m-10+e) == 32-3*e for e in observed), "cost")
    return f"{12*m-9}–{12*m-10+count}" if observed else "—"


def rows():
    """Rebuild all rows and check each count."""
    original = list(range(23, 96, 2)) + [127]
    before, after = ranges(True), ranges(False)
    require(sorted(before) == list(range(23, 76, 2)) + [127], "28 heights")
    require(sorted(after) == list(range(23, 68, 2)) + [121], "24 heights")
    result = []
    for m in sorted(original + [121]):
        a = f"{12*m-9}–{12*m-4}" if m in original else "—"
        b = interval(before, 172, 127, m)
        c = interval(after, 158, 121, m)
        result.append(f"| {m} | {12*m-10} | {a} | {b} | {c} |")
    require(sum(map(len, before.values())) == 89, "89 pairs")
    require(sum(map(len, after.values())) == 70, "70 pairs")
    return result


def credits():
    """Reconstruct the residue table independently and test the exact word lengths."""
    banned = {"0001000", "000020000", "0000110000", "000010100", "00010010",
              "0001011000", "0001001100", "0010101000", "000100200", "0"*17}
    banned |= {w[::-1] for w in banned}
    states = {w[i:] for w in banned for i in range(1, len(w)+1)}
    edges = []
    for u in sorted(states):
        for c in range(3):
            word = str(c)+u
            if not any(word.startswith(w) for w in banned):
                v = max((s for s in states if word.startswith(s)), key=len)
                edges.append((u,c,v))
    x = {(u,r): 0 for u in states for r in range(3)}
    for _ in range(128):
        nxt = x.copy()
        for u,c,v in edges:
            for r in range(3):
                nxt[u,r] = max(nxt[u,r], 1+x[v,(r+c)%3]-4*c-7*((r+c)//3))
        if nxt == x:
            break
        x = nxt
    else:
        raise ValueError("residue relaxation did not converge")
    src = (DOC.parent/"extra/Strip/ModSeventeen.lean").read_text()
    raw = literal_eval(src.split("def table : List Node :=", 1)[1].split("theorem certificate")[0])
    values = {("".join(map(str, u)), r): n for u,*vec in raw for r,n in enumerate(vec)}
    require(values == x and len(raw) == len(states) == 76, "credit mismatch")
    # Independent left-to-right DP. The state is the longest suffix that
    # is a proper prefix of a forbidden word. Costs above 3 may be clipped.
    prefixes = {w[:i] for w in banned for i in range(len(w))}
    trans = {}
    for u in prefixes:
        for c in range(4):
            word = u+str(c)
            if not any(word.endswith(w) for w in banned):
                trans[u,c] = max((s for s in prefixes if word.endswith(s)), key=len)
    best = [0]*18
    front = {"": 0}
    for n in range(1, 307):
        nxt = {}
        for u,b in front.items():
            for c in range(4):
                if b+c <= 17 and (u,c) in trans:
                    v = trans[u,c]
                    nxt[v] = min(nxt.get(v, 18), b+c)
        for b in range(18):
            if nxt and min(nxt.values()) <= b:
                best[b] = n
        front = nxt
        if not front:
            break
    require(not front and all(n <= 16+4*b+7*(b//3) for b,n in enumerate(best)), best)
    # Equality is not needed. At small budgets this upper bound has slack.
    slack = {b: 16+4*b+7*(b//3)-n for b,n in enumerate(best) if n < 16+4*b+7*(b//3)}
    require(slack == {1: 1, 2: 2, 5: 1}, slack)


if __name__ == "__main__":
    credits()
    actual = [s for s in DOC.read_text(encoding="utf-8").splitlines()
              if s.startswith("| ") and s.split("|")[1].strip().isdigit()]
    require(actual == rows(), "published table differs")
    print("PASS 38/228, 28/89, 24/70. Arithmetic only. No upper tests evaluated.")
