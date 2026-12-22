"""Propagate checked binary nogoods without changing the frozen contact solver.

The raw-scope wrapper keeps every refutation tied to its exact v1 base. The
matrix API is also reusable by a separately audited history adapter; a bare
matrix has no claim of correspondence to a physical graph or actual history.
Path consistency preserves complete assignments but does not prove that a
nonempty, underdetermined matrix has a complete coloring.
"""

from copy import deepcopy
from itertools import product

from fourcolor.relation_names import relation_closure
from scripts import quaternary_scoped_nogoods as scoped
from scripts.validate_quaternary_contacts_v2 import check_matrix, require


VERSION = "quaternary-scoped-nogood-closure-v1"


def _matrix(matrix, label):
    """Require a nonempty literal JSON matrix with sound directional encoding."""
    scoped._strict_json(matrix)
    require(type(matrix) is list and bool(matrix), label + " must be nonempty")
    check_matrix(matrix, len(matrix), label)


def _pairs(mask):
    """Read literal ordered pairs independently of producer bit operations."""
    return {(a, b) for a, b in product(range(1, 5), repeat=2)
            if mask & (1 << (4 * (a - 1) + b - 1))}


def _mask(pairs):
    """Encode an independently derived set for exact saved-evidence checking."""
    return sum(1 << (4 * (a - 1) + b - 1) for a, b in pairs)


def _classification(matrix):
    """Read only diagonal candidates; a representative is never a commitment."""
    domains = [[a for a in range(1, 5) if matrix[i][i] & (1 << (5 * (a - 1)))]
               for i in range(len(matrix))]
    status = ("conflict" if any(mask == 0 for row in matrix for mask in row)
              else "solved" if all(len(values) == 1 for values in domains)
              else "underdetermined")
    if status == "solved":
        # Every pair of the unique candidate assignment must actually survive.
        colors = [values[0] for values in domains]
        require(all(matrix[i][j] & (1 << (4 * (colors[i] - 1) + colors[j] - 1))
                    for i, j in product(range(len(matrix)), repeat=2)),
                "singleton assignment violates a final relation")
    return domains, status


def close_matrix(matrix):
    """Return the frozen producer's four-field closure without modifying input.

    The caller must separately establish where the input constraints came
    from. This API alone certifies neither graph provenance nor reachability.
    """
    _matrix(matrix, "initial matrix")
    return relation_closure(matrix)


def audit_matrix_closure(initial, closure):
    """Replay exact literal-set deletions without calling a producer or oracle.

    The existing queue's attempted revision count is checked only as a lower
    bound on actual deletion steps. Nonconflicting output must be a fixed
    point for all triples, including repeated indices which project domains.
    """
    _matrix(initial, "initial matrix")
    scoped._strict_json(closure)
    scoped._fields(closure, ("relations", "trace", "conflict", "revisions"), "closure")
    n = len(initial)
    check_matrix(closure["relations"], n, "closed matrix")
    require(type(closure["conflict"]) is bool, "conflict must be a literal boolean")
    trace = closure["trace"]
    require(type(trace) is list and type(closure["revisions"]) is int
            and closure["revisions"] >= len(trace), "invalid attempted revision count")
    current = [[_pairs(mask) for mask in row] for row in initial]
    for step in trace:
        require(not any(not pairs for row in current for pairs in row),
                "trace continues after a conflict")
        scoped._fields(step, ("i", "j", "via", "before", "left", "right", "after", "removed"), "trace step")
        require(all(type(value) is int for value in step.values()),
                "trace fields must be literal integers")
        i, j, k = step["i"], step["j"], step["via"]
        require(all(0 <= index < n for index in (i, j, k)), "trace index outside matrix")
        before, left, right = current[i][j], current[i][k], current[k][j]
        require((step["before"], step["left"], step["right"])
                == (_mask(before), _mask(left), _mask(right)),
                "trace premises differ from current literal relations")
        after = before & {(a, b) for a, c in left for other, b in right if c == other}
        require(after != before and step["after"] == _mask(after)
                and step["removed"] == _mask(before - after),
                "trace deletion is not exact strict set composition")
        current[i][j] = after
        current[j][i] = {(b, a) for a, b in after}
    replayed = [[_mask(pairs) for pairs in row] for row in current]
    scoped._same(closure["relations"], replayed, "replayed final matrix")
    conflict = any(not pairs for row in current for pairs in row)
    require(closure["conflict"] is conflict, "conflict classification differs")
    if not conflict:
        for i, j, k in product(range(n), repeat=3):
            require(all(any((a, c) in current[i][k] and (c, b) in current[k][j]
                            for c in range(1, 5)) for a, b in current[i][j]),
                    "nonconflict matrix is not a full fixed point")
    domains, status = _classification(replayed)
    return {"passed": True, "status": status, "domains": domains,
            "trace_steps_checked": len(trace),
            "final_fixed_point": "not_required_after_conflict" if conflict else "checked",
            "attempted_revision_telemetry": "lower_bound_checked_not_worklist_replayed",
            "complete_assignment_preservation": "sound_each_step_by_existential_pair_composition"}


def _independent_overlay(base, records):
    """Reconstruct directed bans from full verified proofs, not producer output."""
    scoped._audit_base(base)
    require(base["outcome"]["status"] != "conflict", "base has preexisting structural conflict")
    scoped._strict_json(records)
    require(type(records) is list, "nogood records must be an array")
    sides = base["document"]["sides"]
    current = [[_pairs(mask) for mask in row] for row in base["outcome"]["relations"]]
    clauses, seen = [], set()
    for record in records:
        checked = scoped.verify_probe(record, base["scope"])
        scoped._same(record["base"], base, "nogood original base")
        require(checked["status"] == "learned", "only checked refutations yield nogoods")
        key = scoped._canonical(record["pair"])
        require(key not in seen, "duplicate forbidden pair")
        seen.add(key)
        (left, a), (right, b) = record["pair"]
        i, j = sides.index(left), sides.index(right)
        require((a, b) in current[i][j] and (b, a) in current[j][i],
                "forbidden pair is not present in original relation")
        current[i][j].remove((a, b))
        current[j][i].remove((b, a))
        clauses.append({"pair": deepcopy(record["pair"]), "proof_sha256": scoped._digest(record)})
    return {"version": scoped.OVERLAY_VERSION, "scope": deepcopy(base["scope"]),
            "base_sha256": scoped._digest(base), "side_order": deepcopy(sides),
            "domains": deepcopy(base["outcome"]["domains"]),
            "relations": [[_mask(pairs) for pairs in row] for row in current], "clauses": clauses}


def audit_scoped_nogoods(evidence, expected_scope=None):
    """Check exact raw-scope proofs, independent bans and every closure deletion.

    An optional caller scope binds this artifact to external context. This
    function cannot establish that caller-declared commitments occurred in an
    actual run; a separate history adapter must establish that correspondence.
    """
    scoped._strict_json(evidence)
    scoped._fields(evidence, ("version", "base", "records", "overlay", "closure", "domains", "status"),
                   "scoped closure")
    require(evidence["version"] == VERSION, "scoped closure version differs")
    base = evidence["base"]
    if expected_scope is not None:
        scoped._scope_document(expected_scope)
        scoped._same(base["scope"], expected_scope, "expected closure scope")
    overlay = _independent_overlay(base, evidence["records"])
    scoped._same(evidence["overlay"], overlay, "independently reconstructed overlay")
    checked = audit_matrix_closure(overlay["relations"], evidence["closure"])
    scoped._same(evidence["domains"], checked["domains"], "closure domains")
    scoped._same(evidence["status"], checked["status"], "closure status")
    if checked["status"] == "solved":
        colors = dict(zip(base["document"]["sides"], (values[0] for values in checked["domains"])))
        require(all(colors[side] == color for side, color in base["document"].get("anchors", {}).items())
                and all(line["kind"] == "bridge" or colors[line["left"]] != colors[line["right"]]
                        for line in base["document"]["lines"]),
                "solved assignment violates raw scoped constraints")
    return {**checked, "version": VERSION, "nogoods_checked": len(evidence["records"]),
            "scope_sha256": base["scope"]["scope_sha256"], "producer_runs": 0, "oracle_searches": 0}


def propagate_scoped_nogoods(base, records):
    """Apply checked v1 bans and close them; never choose or commit a color."""
    overlay = scoped.apply_nogoods(base, records)
    closure = close_matrix(overlay["relations"])
    domains, status = _classification(closure["relations"])
    evidence = {"version": VERSION, "base": deepcopy(base), "records": deepcopy(records),
                "overlay": overlay, "closure": closure, "domains": domains, "status": status}
    audit_scoped_nogoods(evidence, base["scope"])
    return evidence
