#!/usr/bin/env python3
"""Audit the sharp8 literals in WordBound.lean using the standard library.

Read fees from right to left. For each state, check the credit inequality
for the longest matching prefix and find a path to zero credit with equality
at every step. These paths certify the exact credits independently of the
algorithm that computed them. The slope and intercept are optimal for the
specified language of fee words. A word need not come from a real board.
"""
from __future__ import annotations

import json
from pathlib import Path
import re


SOURCE = Path(__file__).resolve().parents[1] / "Strip" / "WordBound.lean"
BASE = ("0001000", "000020000", "0000110000", "000010100", "00010010",
        "0001011000", "0001001100", "0010101000", "000100200")
EXTRA = ("000101010100", "000100110100", "00001100011")
S, T, P = 3, 10, 21
RUN = 8


def require(condition: bool, why: str) -> None:
    """Preserve all checks when Python is run with optimization."""
    if not condition:
        raise ValueError(why)


def literal(text: str, name: str, kind: str) -> list:
    """Read a single numeric list declaration with no expression evaluation."""
    heading = rf"(?m)^def\s+{name}\s*:\s*{re.escape(kind)}\s*:=\s*"
    matches = list(re.finditer(heading, text))
    require(len(matches) == 1, f"missing or repeated {name}")
    raw = text[matches[0].end():]
    end = re.search(r"(?m)^\s*$", raw)
    if end:
        raw = raw[:end.start()]
    require(re.fullmatch(r"[\s0-9,()\[\]]+", raw) is not None, f"invalid {name} literal")
    return json.loads(raw.replace("(", "[").replace(")", "]"))


def word(digits: list[int]) -> str:
    """Keep leading zeros and rule out ambiguous multi-digit symbols."""
    require(isinstance(digits, list) and all(d in (0, 1, 2) for d in digits), "invalid word")
    return "".join(map(str, digits))


def read(text: str) -> tuple[set[str], dict[str, int]]:
    """Check both the input words and the entire set of expected state keys."""
    patterns = tuple(map(word, literal(text, "patterns", "List (List Nat)")))
    require(patterns == BASE + EXTRA, "fee patterns changed")
    blocked = set(patterns) | {w[::-1] for w in patterns} | {"0" * RUN}
    require(f"check {RUN} {S} {T} sharp8 = true" in text, "wrong slope or run length")
    states = literal(text, "sharp8", "List State")
    require(len(states) == 91 and states[0] == [[], P], "wrong count or initial credit")
    credit = {word(key): p for key, p in states}
    require(all(type(p) is int and p >= 0 for p in credit.values()), "invalid credit")
    # Every proper suffix is admissible here and can itself be read as input.
    suffixes = {w[i:] for w in blocked for i in range(1, len(w) + 1)}
    require(len(credit) == len(states) and set(credit) == suffixes, "wrong state keys")
    require(all(b not in u for b in blocked for u in credit), "inadmissible state")
    return blocked, credit


def audit(text: str) -> dict:
    """Test every edge, including the reset that covers every fee at least three."""
    blocked, credit = read(text)
    require(S + P <= 3*T, "reset cannot pay for the empty state")
    predecessors = {u: set() for u in credit}
    edges = 0
    for u, p in credit.items():
        for c in range(4):
            new = str(c) + u
            if any(new.startswith(b) for b in blocked):
                continue
            v = max((w for w in credit if new.startswith(w)), key=len)
            require(S + credit[v] <= p + T*c, f"insufficient credit at {u!r}, fee {c}")
            edges += 1
            if S + credit[v] == p + T*c:
                predecessors[v].add(u)

    # A tight path ending at zero proves the starting credit is attained.
    # Simply checking for an outgoing tight edge could accept an inflated cycle.
    attained = {u for u, p in credit.items() if p == 0}
    pending = list(attained)
    while pending:
        v = pending.pop()
        for u in predecessors[v] - attained:
            attained.add(u)
            pending.append(u)
    require(attained == set(credit), "unattained potential")

    # Each possible starting offset in the infinite periodic word is checked.
    # Taking k copies and letting k grow forces t/s >= 10/3 for any fixed p.
    cycle = "0000000102"
    for b in blocked:
        copies = 1 + (len(b) + len(cycle) - 1) // len(cycle)
        require(b not in cycle * copies, "forbidden word in periodic witness")
    require(S*len(cycle) == T*sum(map(int, cycle)), "slope witness failed")
    empty_run = "0" * (RUN - 1)
    require(all(b not in empty_run for b in blocked) and S*len(empty_run) == P,
            "intercept witness failed")
    return {"states": len(credit), "edges": edges, "attained": len(attained),
            "periodic_word": cycle, "zero_run": len(empty_run),
            "s": S, "t": T, "p": P}


def negative(text: str) -> int:
    """Perturb each credit, each forbidden word and the slope independently."""
    name = "def sharp8 : List State := ["
    head, rest = text.split(name)
    body, tail = rest.split("theorem okSharp")
    cases = []
    for match in re.finditer(r"\(\[[0-9,]*\], (\d+)\)", body):
        for shift in (-1, 1):
            value = int(match[1])+shift
            if value >= 0:
                damaged = body[:match.start(1)]+str(value)+body[match.end(1):]
                cases.append(head+name+damaged+"theorem okSharp"+tail)
    for pattern in BASE+EXTRA:
        cases.append(text.replace("["+",".join(pattern)+"]", "[0,1,2,1,0]", 1))
    cases.append(text.replace("check 8 3 10 sharp8", "check 8 3 9 sharp8"))
    require(len(cases) == 193 and len(set(cases)) == 193, "wrong negative suite")
    for i, changed in enumerate(cases):
        try:
            audit(changed)
        except ValueError:
            continue
        raise ValueError(f"accepted damaged input {i}")
    return len(cases)


if __name__ == "__main__":
    source = SOURCE.read_text(encoding="utf-8")
    result = audit(source)
    result["rejected_mutations"] = negative(source)
    print(json.dumps(result, sort_keys=True))
