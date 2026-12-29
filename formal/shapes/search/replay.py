"""Independent positive-hint RUP replay for the finite colour checks."""
from time import monotonic


def require(test, why):
    """All tests remain active under Python -O."""
    if not test:
        raise ValueError(why)


def clock(deadline):
    """Timeout is inconclusive, never evidence of unsatisfiability."""
    if monotonic() >= deadline:
        raise TimeoutError("inconclusive: replay time limit reached")


def check_lrat(clauses, n, lines, deadline):
    """Check every added clause by reverse unit propagation.

    Assume the negation of the proposed clause. Each live hinted clause
    must have exactly one unassigned literal, forcing it true, or none,
    yielding a conflict. A satisfied clause cannot be used as a hint.
    A final empty clause proves the original formula inconsistent.
    """
    db = dict(enumerate(clauses, 1))
    last = len(db)
    additions = deleted = hints = 0
    for raw in lines:
        clock(deadline)
        fields = raw.split()
        require(len(fields) >= 3 and fields[-1] == "0", "malformed LRAT line")
        if fields[1] == "d":
            require(int(fields[0]) == last, "unexpected LRAT deletion id")
            for token in fields[2:-1]:
                key = int(token)
                require(key in db, ("unknown deletion", key))
                del db[key]
                deleted += 1
            continue
        nums = list(map(int, fields))
        sep = nums.index(0)
        key = nums[0]
        q, trail = tuple(nums[1:sep]), nums[sep+1:-1]
        require(key == last+1 and trail and len(q) == len(set(q))
                and all(1 <= abs(x) <= n for x in q), ("invalid addition", key))
        truth = {-lit for lit in q}
        require(truth.isdisjoint(q), ("tautology", key))
        conflict = False
        for hint in trail:
            require(not conflict and hint > 0 and hint in db, ("bad RUP hint", key, hint))
            hints += 1
            unit = None
            for lit in db[hint]:
                if -lit in truth:
                    continue
                require(lit not in truth and unit is None, ("non-unit hint", key, hint))
                unit = lit
            if unit is None:
                conflict = True
            else:
                truth.add(unit)
        require(conflict, ("missing RUP conflict", key))
        db[key] = q
        last = key
        additions += 1
    require(additions > 0 and db.get(last) == (), "no final empty clause")
    return {"additions": additions, "removed_clauses": deleted, "hints": hints,
            "empty_clause_id": last}


def proof_controls(deadline):
    """Accept a tiny refutation and reject six distinct malformed traces."""
    sample = [(1,), (-1,)]
    check_lrat(sample, 1, ["3 0 1 2 0"], deadline)
    invalid = [["3 0 1 0"], ["3 0 1 -2 0"], ["3 0 7 0"], ["3 1 0 1 0"],
               ["2 d 1 0", "3 0 1 2 0"], ["3 0 1 1 2 0"]]
    for trace in invalid:
        try:
            check_lrat(sample, 1, trace, deadline)
        except ValueError:
            continue
        raise ValueError(("invalid trace accepted", trace))
    return {"accepted": 1, "rejected": len(invalid)}

def accepts(clauses, positives):
    """True exactly when assigning these and only these variables true works."""
    return all(any((v > 0) == (abs(v) in positives) for v in clause) for clause in clauses)
