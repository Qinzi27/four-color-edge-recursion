"""Learn binary forbidden pairs from replayed, explicitly scoped refutations.

For the raw contact constraints and literal commitments/assumptions S, a
checked contradiction under S plus u=a and v=b proves u!=a OR v!=b under S.
The two tested literals are discharged; every other premise stays in S.
This first version accepts no supplied derived domains, EQ or logical NEQ.
It rederives a fresh structural base and permits reuse only in that exact
scope. A nonconflicting trial is inconclusive, not an extendibility proof.
The commitment/assumption roles are caller declarations. This module does not
certify that any commitment occurred in an earlier producer execution; that
history-to-scope bridge is outside this first version.

The returned relation overlay is separate from the frozen propagator and
never commits a color. Its domains are unchanged. The existing independent
checkers are reused for trace replay; their modules transitively import the
offline oracle, but no oracle function is called here or by these checks.
"""

from copy import deepcopy
from hashlib import sha256
from itertools import combinations
import json

from scripts.check_quaternary_triangle_saturation import audit_saturation_contacts
from scripts.quaternary_triangle_saturation_owned_contacts import propagate_owned_contacts
from scripts.validate_quaternary_contacts_v2 import raw_metadata, require


VERSION = "quaternary-scoped-binary-nogoods-v1"
SCOPE_VERSION = VERSION + "/scope"
BASE_VERSION = VERSION + "/base"
PROBE_VERSION = VERSION + "/probe"
OVERLAY_VERSION = VERSION + "/overlay"


def _strict_json(value, active=None):
    """Accept only literal JSON trees, not subclasses, floats or cyclic objects.

    Booleans are valid in existing producer metadata but never color literals.
    Canonical JSON equality below also distinguishes True from the integer 1.
    """
    if value is None or type(value) in (str, int, bool):
        return
    require(type(value) in (list, dict), "evidence must be a literal JSON tree")
    active = set() if active is None else active
    require(id(value) not in active, "cyclic evidence is not JSON")
    active.add(id(value))
    if type(value) is dict:
        require(all(type(key) is str for key in value), "JSON keys must be literal strings")
        children = value.values()
    else:
        children = value
    for child in children:
        _strict_json(child, active)
    active.remove(id(value))


def _canonical(value):
    """Serialize exact typed JSON; mapping order has no mathematical meaning."""
    _strict_json(value)
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False)


def _digest(value):
    """Bind stored evidence to its full canonical content, not just a label."""
    return sha256(_canonical(value).encode("utf-8")).hexdigest()


def _same(actual, expected, label):
    """Compare typed JSON so bool/int equality cannot authorize evidence reuse."""
    require(_canonical(actual) == _canonical(expected), label + " differs")


def _fields(value, names, label):
    """Reject omitted and additional fields at each new public schema boundary."""
    require(type(value) is dict and set(value) == set(names), label + " fields differ")


def _raw_document(document):
    """Validate raw constraints without trusting any externally derived premise."""
    _strict_json(document)
    require(type(document) is dict, "raw document must be an object")
    # Empty legacy containers carry no premise. Preserve them in the scope so
    # even their presence/absence cannot accidentally widen reuse in this v1.
    require(type(document.get("states", {})) is dict and not document.get("states", {}),
            "scope cannot contain supplied state restrictions")
    require(type(document.get("equal_names", [])) is list and not document.get("equal_names", []),
            "scope cannot contain supplied equalities")
    require(type(document.get("different_names", [])) is list
            and not document.get("different_names", []),
            "scope cannot contain supplied logical inequalities")
    checked = deepcopy(document)
    checked.pop("different_names", None)
    raw_metadata(checked)


def _literal_map(value, sides, label):
    """Check explicit names; a smallest remaining candidate is not a commitment."""
    require(type(value) is dict and all(type(side) is str and side in sides
            and type(color) is int and 1 <= color <= 4 for side, color in value.items()),
            label + " must map known sides to literal integer names 1..4")


def _scope_document(scope):
    """Validate full scope content and reconstruct exactly its literal premises."""
    _strict_json(scope)
    _fields(scope, ("version", "document", "commitments", "assumptions", "scope_sha256"), "scope")
    require(scope["version"] == SCOPE_VERSION, "scope version differs")
    _raw_document(scope["document"])
    sides = scope["document"]["sides"]
    _literal_map(scope["commitments"], sides, "commitments")
    _literal_map(scope["assumptions"], sides, "assumptions")
    body = {key: value for key, value in scope.items() if key != "scope_sha256"}
    _same(scope["scope_sha256"], _digest(body), "scope digest")
    document = deepcopy(scope["document"])
    document.pop("different_names", None)
    for literals in (scope["commitments"], scope["assumptions"]):
        for side, color in literals.items():
            anchors = document.setdefault("anchors", {})
            require(side not in anchors or anchors[side] == color,
                    "scope contains contradictory literal commitments/assumptions")
            anchors[side] = color
    raw_metadata(document)
    return document


def make_scope(document, commitments=None, assumptions=None):
    """Snapshot raw input and separately named permanent/temporary assumptions.

    Compatible overlap is allowed. Different names for the same side are an
    invalid scope; physical conflicts between different sides remain valid
    inputs and are classified by propagation. Array order, identity, and the
    role of each literal stay bound even if a stronger scope would be sound.
    Role labels are caller declarations, not evidence of actual past commits.
    """
    scope = {"version": SCOPE_VERSION, "document": deepcopy(document),
             "commitments": deepcopy({} if commitments is None else commitments),
             "assumptions": deepcopy({} if assumptions is None else assumptions)}
    scope["scope_sha256"] = _digest(scope)
    _scope_document(scope)
    return scope


def _audit_base(base):
    """Replay a stored base from raw premises, without invoking its producer."""
    _strict_json(base)
    _fields(base, ("version", "scope", "document", "outcome"), "base")
    require(base["version"] == BASE_VERSION, "base version differs")
    document = _scope_document(base["scope"])
    _same(base["document"], document, "base scoped document")
    audited = audit_saturation_contacts(document, base["outcome"])
    require(audited["passed"] is True, "base structural audit failed")
    return audited


def prepare_scope(scope):
    """Rederive and independently audit the structural consequences of S only."""
    document = _scope_document(scope)
    base = {"version": BASE_VERSION, "scope": deepcopy(scope),
            "document": document, "outcome": propagate_owned_contacts(document)}
    _audit_base(base)
    return base


def _nonconflicting_base(base):
    """Do not learn a vacuous pair clause when S is already structurally false."""
    _audit_base(base)
    require(base["outcome"]["status"] != "conflict", "base has preexisting structural conflict")


def candidate_pairs(base):
    """List current matrix-allowed pairs, by side order then increasing names.

    Only two distinct unresolved, unanchored sides are eligible. This list is
    determined entirely from structural data, never from offline answer files.
    """
    _nonconflicting_base(base)
    document, outcome = base["document"], base["outcome"]
    sides, anchors = document["sides"], document.get("anchors", {})
    unresolved = [i for i, side in enumerate(sides)
                  if side not in anchors and len(outcome["domains"][i]) > 1]
    return [[[sides[i], a], [sides[j], b]]
            for i, j in combinations(unresolved, 2)
            for a in outcome["domains"][i] for b in outcome["domains"][j]
            if outcome["relations"][i][j] & (1 << (4 * (a - 1) + b - 1))]


def _trial_document(base, pair):
    """Check the canonical pair and discharge only these two extra literals."""
    _strict_json(pair)
    require(type(pair) is list and len(pair) == 2
            and all(type(item) is list and len(item) == 2 and type(item[0]) is str
                    and type(item[1]) is int and 1 <= item[1] <= 4 for item in pair),
            "pair must contain two literal side/name arrays")
    sides, outcome = base["document"]["sides"], base["outcome"]
    require(all(item[0] in sides for item in pair), "pair has unknown side")
    (left, a), (right, b) = pair
    i, j = sides.index(left), sides.index(right)
    require(i < j, "pair side order must be distinct and canonical")
    anchors = base["document"].get("anchors", {})
    require(all(side not in anchors and len(outcome["domains"][index]) > 1
                for side, index in ((left, i), (right, j))),
            "pair sides must be unanchored and unresolved")
    require(a in outcome["domains"][i] and b in outcome["domains"][j],
            "pair literal is outside current domain")
    require(outcome["relations"][i][j] & (1 << (4 * (a - 1) + b - 1)),
            "pair is already excluded by the structural base")
    trial = deepcopy(base["document"])
    trial.setdefault("anchors", {}).update({left: a, right: b})
    return trial


def probe_pair(base, pair):
    """Produce a scope-bound contradiction certificate, or an inconclusive trial."""
    _nonconflicting_base(base)
    trial = _trial_document(base, pair)
    outcome = propagate_owned_contacts(trial)
    record = {"version": PROBE_VERSION, "base": deepcopy(base), "pair": deepcopy(pair),
              "trial_document": trial, "trial_outcome": outcome,
              "status": "learned" if outcome["status"] == "conflict" else "inconclusive"}
    verify_probe(record, base["scope"])
    return record


def verify_probe(record, expected_scope):
    """Independently replay the complete certificate without producer/oracle calls.

    Scope hashes are checked but never replace exact content comparison. The
    trial starts with S, not with caller-supplied derived domains or equalities.
    """
    _strict_json(record)
    _fields(record, ("version", "base", "pair", "trial_document", "trial_outcome", "status"), "probe")
    require(record["version"] == PROBE_VERSION, "probe version differs")
    _scope_document(expected_scope)
    _same(record["base"]["scope"], expected_scope, "probe expected scope")
    _nonconflicting_base(record["base"])
    trial = _trial_document(record["base"], record["pair"])
    _same(record["trial_document"], trial, "probe hypothesis document")
    audited = audit_saturation_contacts(trial, record["trial_outcome"])
    require(audited["passed"] is True, "trial structural audit failed")
    status = "learned" if record["trial_outcome"]["status"] == "conflict" else "inconclusive"
    _same(record["status"], status, "probe refutation classification")
    return {"passed": True, "status": status,
            "scope_sha256": expected_scope["scope_sha256"], "pair": deepcopy(record["pair"])}


def apply_nogoods(base, records):
    """Copy the matrix and remove exactly each checked pair and its transpose.

    Every record must refer to this identical base and scope. Duplicate pairs
    are rejected rather than counted twice. Domains and the frozen producer
    remain untouched; this overlay is not a new propagation or choice policy.
    """
    _nonconflicting_base(base)
    require(type(records) is list, "nogood records must be an array")
    sides = base["document"]["sides"]
    relations, clauses, seen = deepcopy(base["outcome"]["relations"]), [], set()
    for record in records:
        verified = verify_probe(record, base["scope"])
        _same(record["base"], base, "nogood original base")
        require(verified["status"] == "learned", "only checked refutations yield nogoods")
        key = _canonical(record["pair"])
        require(key not in seen, "duplicate forbidden pair")
        seen.add(key)
        (left, a), (right, b) = record["pair"]
        i, j = sides.index(left), sides.index(right)
        relations[i][j] &= ~(1 << (4 * (a - 1) + b - 1))
        relations[j][i] &= ~(1 << (4 * (b - 1) + a - 1))
        clauses.append({"pair": deepcopy(record["pair"]), "proof_sha256": _digest(record)})
    return {"version": OVERLAY_VERSION, "scope": deepcopy(base["scope"]),
            "base_sha256": _digest(base), "side_order": deepcopy(sides),
            "domains": deepcopy(base["outcome"]["domains"]),
            "relations": relations, "clauses": clauses}
