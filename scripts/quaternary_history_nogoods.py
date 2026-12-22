"""Bind scoped binary refutations to independently checked low-color prefixes.

Only original constraints and actual retained commitments are premises. Raw
EQ/NEQ learning, rejected-color restrictions and nested propagation are replayed
before a persistent document is accepted. Truncation is a read-only projection
of saved evidence, never a new producer run or an extendibility assertion.
Future events are omitted from every base and pair trial. Scope reuse requires
identical complete content; stronger commitments receive a new scope.
"""

from copy import deepcopy
from hashlib import sha256
from itertools import combinations
import json
from math import isfinite

from scripts import quaternary_scoped_nogoods as scoped
from scripts.audit_quaternary_geometry import audit_geometry
from scripts.audit_quaternary_triangle_saturation import (
    _bind_envelope, check_saved_schedule, check_transitions,
)
from scripts.check_quaternary_triangle_saturation import audit_saturation_contacts
from scripts.quaternary_nogood_closure import close_matrix, audit_matrix_closure
from scripts.quaternary_triangle_saturation_owned_contacts import propagate_owned_contacts
from scripts.scan_low_color_obstruction_states import persistent_phases
from scripts.validate_quaternary_contacts_v2 import require


VERSION = "quaternary-history-binary-nogoods-v1"
SCOPE_VERSION = VERSION + "/scope"
BASE_VERSION = VERSION + "/base"
PROBE_VERSION = VERSION + "/probe"
CLOSURE_VERSION = VERSION + "/closure"


def _json_tree(value, active=None):
    """Permit finite geometry coordinates but reject aliases and cyclic trees."""
    if value is None or type(value) in (str, int, bool):
        return
    if type(value) is float:
        require(isfinite(value), "nonfinite geometry coordinate")
        return
    require(type(value) in (list, dict), "history evidence must be literal JSON")
    active = set() if active is None else active
    require(id(value) not in active, "cyclic history evidence")
    active.add(id(value))
    if type(value) is dict:
        require(all(type(key) is str for key in value), "history keys must be strings")
        children = value.values()
    else:
        children = value
    for child in children:
        _json_tree(child, active)
    active.remove(id(value))


def _canonical(value):
    """Typed JSON equality keeps bool/int and integer/float aliases distinct."""
    _json_tree(value)
    return json.dumps(value, sort_keys=True, ensure_ascii=False,
                      separators=(",", ":"), allow_nan=False)


def _digest(value):
    """Hashes locate evidence; callers must also compare its complete content."""
    return sha256(_canonical(value).encode("utf-8")).hexdigest()


def _same(actual, expected, label):
    """Reject any difference in complete typed JSON evidence."""
    require(_canonical(actual) == _canonical(expected), label + " differs")


def _history(raw, envelope, geometry, adapted):
    """Check raw learning, all mutations and schedules without running search."""
    scoped._strict_json(raw)
    scoped._strict_json(envelope)
    scoped._fields(envelope, ("schema_version", "policy", "original_input", "learning",
                              "augmented_input", "run", "oracle_feedback_to_producer",
                              "old_colors_read"), "history envelope")
    augmented, run, eq_check, neq_check = _bind_envelope(raw, envelope)
    scoped._fields(run, ("schema_version", "policy", "probe", "schedule", "original_input",
                        "phases", "events", "final_phase", "status", "reason", "colors",
                        "name_states", "domains", "choices", "probes", "rejections",
                        "backtracks", "decision_limit", "probe_limit", "oracle_feedback_to_producer",
                        "old_colors_read", "scope"), "history run")
    require((geometry is None) == (adapted is None), "geometry and adapter must be paired")
    geometry_check = None
    if geometry is not None:
        _same(adapted["contact_document"], raw, "history adapter raw input")
        geometry_check, _ = audit_geometry(geometry, adapted)
    for field in ("schema_version", "final_phase", "choices", "probes", "rejections",
                  "backtracks", "decision_limit", "probe_limit"):
        require(type(run[field]) is int and run[field] >= 0,
                "history integer field invalid: " + field)
    require(type(run["phases"]) is list and bool(run["phases"])
            and type(run["events"]) is list, "history lacks phases or events")
    require(run["phases"][0]["kind"] == "main", "history initial phase is not main")
    # The legacy linkage checker is supplemented with literal types and strict
    # allocation order, so True cannot alias phase 1 and phases cannot reorder.
    consumed = 1
    for event in run["events"]:
        scoped._fields(event, ("side", "symbol", "candidates_before", "selection",
                              "before_phase", "trial_phase", "kind", "after_phase",
                              "extension_claim"), "history event")
        for field in ("before_phase", "trial_phase", "after_phase", "symbol"):
            require(type(event[field]) is int and event[field] >= 0,
                    "history event integer invalid: " + field)
        require(event["trial_phase"] == consumed, "history trial allocation differs")
        consumed += 1
        if event["kind"] == "reject":
            require(event["after_phase"] == consumed, "rejection main allocation differs")
            consumed += 1
        else:
            require(event["kind"] == "commit"
                    and event["after_phase"] == event["trial_phase"], "invalid retained trial")
    require(consumed == len(run["phases"]), "history has unallocated phases")
    for phase in run["phases"]:
        scoped._fields(phase, ("kind", "document", "outcome"), "history phase")
    phase_checks = [audit_saturation_contacts(p["document"], p["outcome"])
                    for p in run["phases"]]
    check_transitions(augmented, run, phase_checks)
    schedule = check_saved_schedule(augmented, run, geometry,
        {name: run[name] for name in ("decision_limit", "probe_limit")})
    retained = persistent_phases(run)
    committed = {}
    for event in run["events"]:
        if event["kind"] == "commit":
            committed[event["side"]] = event["symbol"]
    _same(run["phases"][run["final_phase"]]["document"].get("anchors", {}),
          {**raw.get("anchors", {}), **committed}, "history actual anchor premises")
    return {"passed": True, "equalities": eq_check, "inequalities": neq_check,
            "geometry": geometry_check, "schedule": schedule,
            "commitments": committed, "persistent_phases": [p for p, _ in retained]}


def _scope(scope):
    """Replay only the saved prefix and reconstruct its proved persistent phase."""
    _json_tree(scope)
    scoped._fields(scope, ("version", "original_input", "prefix", "event_count",
                          "commitments", "assumptions", "geometry", "adapted",
                          "source_envelope_sha256", "scope_sha256"), "history scope")
    require(scope["version"] == SCOPE_VERSION, "history scope version differs")
    require(type(scope["event_count"]) is int and scope["event_count"] >= 0,
            "history prefix count is not a literal integer")
    source = scope["source_envelope_sha256"]
    require(type(source) is str and len(source) == 64
            and all(c in "0123456789abcdef" for c in source), "invalid provenance digest")
    _same(scope["scope_sha256"], _digest({k: v for k, v in scope.items()
          if k != "scope_sha256"}), "history scope digest")
    _same(scope["assumptions"], {}, "history persistent scope has temporary assumptions")
    run = scope["prefix"]["run"]
    require(len(run["events"]) == scope["event_count"]
            and run["probe_limit"] == scope["event_count"], "prefix cut budget differs")
    checked = _history(scope["original_input"], scope["prefix"],
                       scope["geometry"], scope["adapted"])
    _same(scope["commitments"], checked["commitments"], "prefix actual commitments")
    return run["phases"][run["final_phase"]], checked


def make_history_scope(raw, envelope, event_count, geometry=None, adapted=None):
    """Check full saved history, then retain exactly the requested event prefix.

    The prefix's probe budget records the read-only cut, not a new execution.
    Its source digest is provenance only: every later check proves the prefix
    from its raw input again, without needing or importing future events.
    """
    # The geometric producer's one native tuple is serialized as a JSON array
    # by the existing archive writer. Normalize only that known field at this
    # constructor boundary; saved scopes and later replay still require JSON.
    envelope = deepcopy(envelope)
    for event in envelope["run"]["events"]:
        selection = event["selection"]
        if type(selection.get("priority")) is tuple:
            selection["priority"] = list(selection["priority"])
    _history(raw, envelope, geometry, adapted)
    require(type(event_count) is int and 0 <= event_count <= len(envelope["run"]["events"]),
            "event_count must select a retained event prefix")
    prefix = deepcopy(envelope)
    run = prefix["run"]
    run["events"] = run["events"][:event_count]
    final_index = run["events"][-1]["after_phase"] if event_count else 0
    run["phases"] = run["phases"][:final_index + 1]
    run["final_phase"] = final_index
    run["choices"] = sum(e["kind"] == "commit" for e in run["events"])
    run["rejections"] = event_count - run["choices"]
    run["probes"] = run["probe_limit"] = event_count
    final = run["phases"][final_index]["outcome"]
    for field in ("colors", "name_states", "domains"):
        run[field] = deepcopy(final[field])
    if final["status"] == "underdetermined":
        run["status"] = "incomplete"
        run["reason"] = ("decision-limit-exhausted" if run["choices"] == run["decision_limit"]
                         else "probe-limit-exhausted")
    else:
        run["status"] = final["status"]
        run["reason"] = ("complete-coloring-verified" if final["status"] == "solved"
                         else "propagation-conflict-under-current-commitments")
    scope = {"version": SCOPE_VERSION, "original_input": deepcopy(raw), "prefix": prefix,
             "event_count": event_count, "commitments": {
                 e["side"]: e["symbol"] for e in run["events"] if e["kind"] == "commit"},
             "assumptions": {}, "geometry": deepcopy(geometry), "adapted": deepcopy(adapted),
             "source_envelope_sha256": _digest(envelope)}
    scope["scope_sha256"] = _digest(scope)
    _scope(scope)
    return scope


def _base(base):
    """Bind the complete base to the independently replayed persistent outcome."""
    _json_tree(base)
    scoped._fields(base, ("version", "scope", "document", "outcome"), "history base")
    require(base["version"] == BASE_VERSION, "history base version differs")
    phase, check = _scope(base["scope"])
    _same(base["document"], phase["document"], "history base persistent document")
    _same(base["outcome"], phase["outcome"], "history base persistent outcome")
    return check


def prepare_history_base(scope):
    """Reuse a checked persistent outcome, with zero producer/propagation calls."""
    phase, _ = _scope(scope)
    return {"version": BASE_VERSION, "scope": deepcopy(scope),
            "document": deepcopy(phase["document"]), "outcome": deepcopy(phase["outcome"])}


def _nonconflicting_base(base):
    """A preexisting contradiction cannot justify a newly learned pair clause."""
    _base(base)
    require(base["outcome"]["status"] != "conflict", "history base already conflicts")


def history_candidate_pairs(base):
    """Enumerate structural candidates in input-side then increasing-color order."""
    _nonconflicting_base(base)
    sides = base["document"]["sides"]
    domains, relations = base["outcome"]["domains"], base["outcome"]["relations"]
    unresolved = [i for i, side in enumerate(sides)
                  if side not in base["document"].get("anchors", {}) and len(domains[i]) > 1]
    return [[[sides[i], a], [sides[j], b]] for i, j in combinations(unresolved, 2)
            for a in domains[i] for b in domains[j]
            if relations[i][j] & (1 << (4 * (a - 1) + b - 1))]


def probe_history_pair(base, pair):
    """Run structural propagation under two extra literals, never an exact oracle."""
    _nonconflicting_base(base)
    trial = scoped._trial_document(base, pair)
    outcome = propagate_owned_contacts(trial)
    record = {"version": PROBE_VERSION, "base": deepcopy(base), "pair": deepcopy(pair),
              "trial_document": trial, "trial_outcome": outcome,
              "status": "learned" if outcome["status"] == "conflict" else "inconclusive"}
    verify_history_probe(record, base["scope"])
    return record


def verify_history_probe(record, expected_scope):
    """Discharge only the pair assumptions after replaying the entire prefix."""
    _json_tree(record)
    scoped._fields(record, ("version", "base", "pair", "trial_document", "trial_outcome", "status"),
                   "history pair record")
    require(record["version"] == PROBE_VERSION, "history pair version differs")
    _same(record["base"]["scope"], expected_scope, "history expected scope")
    _nonconflicting_base(record["base"])
    trial = scoped._trial_document(record["base"], record["pair"])
    scoped._strict_json(record["trial_document"])
    scoped._strict_json(record["trial_outcome"])
    _same(record["trial_document"], trial, "history pair assumptions")
    checked = audit_saturation_contacts(trial, record["trial_outcome"])
    require(checked["passed"] is True, "history pair structural replay failed")
    status = "learned" if record["trial_outcome"]["status"] == "conflict" else "inconclusive"
    _same(record["status"], status, "history pair classification")
    return {"passed": True, "status": status, "pair": deepcopy(record["pair"]),
            "scope_sha256": expected_scope["scope_sha256"]}


def _overlay(base, records):
    """Reconstruct exactly the checked binary deletions and their transposes."""
    _nonconflicting_base(base)
    require(type(records) is list, "history records must be an array")
    matrix, seen = deepcopy(base["outcome"]["relations"]), set()
    sides = base["document"]["sides"]
    for record in records:
        checked = verify_history_probe(record, base["scope"])
        _same(record["base"], base, "history nogood exact base")
        require(checked["status"] == "learned", "inconclusive history pair is not a nogood")
        key = _canonical(record["pair"])
        require(key not in seen, "duplicate history nogood")
        seen.add(key)
        (left, a), (right, b) = record["pair"]
        i, j = sides.index(left), sides.index(right)
        matrix[i][j] &= ~(1 << (4 * (a - 1) + b - 1))
        matrix[j][i] &= ~(1 << (4 * (b - 1) + a - 1))
    return matrix


def propagate_history_nogoods(base, records):
    """Feed verified clauses into relation closure without committing a color."""
    overlay = _overlay(base, records)
    closure = close_matrix(overlay)
    checked = audit_matrix_closure(overlay, closure)
    result = {"version": CLOSURE_VERSION, "base": deepcopy(base), "records": deepcopy(records),
              "overlay": overlay, "closure": closure, "domains": checked["domains"],
              "status": checked["status"]}
    audit_history_nogoods(result, base["scope"])
    return result


def _audit_overlay(base, records):
    """Build relation sets independently of the producer's directional bit clears."""
    _nonconflicting_base(base)
    require(type(records) is list, "history records must be an array")
    sides = base["document"]["sides"]
    # Decode every original relation before consuming clauses. A clause removes
    # one ordered pair in each direction; no unrelated bit can disappear.
    allowed = [[{(a, b) for a in range(1, 5) for b in range(1, 5)
                  if mask & (1 << (4 * (a - 1) + b - 1))} for mask in row]
               for row in base["outcome"]["relations"]]
    seen = set()
    for record in records:
        verified = verify_history_probe(record, base["scope"])
        _same(record["base"], base, "audited history nogood exact base")
        require(verified["status"] == "learned", "audited history pair lacks a refutation")
        identity = _canonical(record["pair"])
        require(identity not in seen, "duplicate audited history nogood")
        seen.add(identity)
        (left, a), (right, b) = record["pair"]
        i, j = sides.index(left), sides.index(right)
        require((a, b) in allowed[i][j] and (b, a) in allowed[j][i],
                "audited forbidden pair was absent from its base")
        allowed[i][j].remove((a, b))
        allowed[j][i].remove((b, a))
    return [[sum(1 << (4 * (a - 1) + b - 1) for a, b in pairs)
             for pairs in row] for row in allowed]


def audit_history_nogoods(envelope, expected_scope):
    """Replay provenance and every matrix deletion without any production call."""
    _json_tree(envelope)
    scoped._fields(envelope, ("version", "base", "records", "overlay", "closure", "domains", "status"),
                   "history closure envelope")
    require(envelope["version"] == CLOSURE_VERSION, "history closure version differs")
    _same(envelope["base"]["scope"], expected_scope, "history closure expected scope")
    initial = _audit_overlay(envelope["base"], envelope["records"])
    _same(envelope["overlay"], initial, "history closure exact overlay")
    checked = audit_matrix_closure(initial, envelope["closure"])
    _same(envelope["domains"], checked["domains"], "history closure domains")
    _same(envelope["status"], checked["status"], "history closure status")
    return {"passed": True, "scope_sha256": expected_scope["scope_sha256"],
            "nogoods": len(envelope["records"]), "closure": checked,
            "producer_calls": 0, "oracle_calls": 0,
            "scope": "Checked raw constraints and actual prefix commitments only; surviving "
                     "underdetermined relations do not establish extendibility."}
