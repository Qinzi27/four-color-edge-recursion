"""Independently replay a flat chain of new low-color decisions.

The seed is a complete certified single step, not an arbitrary matrix or hash.
Every following state is reconstructed from its checked immediate predecessor.
Literal-set projection and intersection preserve binary restrictions across
commitments and rejections. No production function or exact search is called;
the frozen geometric priority helper is shared only to check scheduling.
Certificate integrity does not prove that an incomplete commitment extends.
"""

from copy import deepcopy
from itertools import product

from fourcolor.global_restart import current_segments
from fourcolor.level_sides import level_metadata
from fourcolor.whole_lines import build_whole_lines
from scripts import quaternary_history_nogoods as history
from scripts import quaternary_scoped_nogoods as scoped
from scripts.audit_quaternary_low_color import _selection
from scripts.check_quaternary_nogood_step import audit_low_color_step
from scripts.check_quaternary_triangle_saturation import audit_saturation_contacts
from scripts.quaternary_nogood_closure import audit_matrix_closure
from scripts.validate_quaternary_contacts_v2 import require


VERSION = "quaternary-nogood-continuation-chain-v1"
STATE_FIELDS = ("document", "relations", "domains", "status", "commitments")
EVENT_FIELDS = ("index", "selection", "literal", "kind", "trial", "after",
                "commitments_before", "commitments_after", "mass_before", "mass_after",
                "extension_claim")
STAGE_FIELDS = ("document", "structural_outcome", "projected_relations", "intersection",
                "closure", "domains", "status")


def _pairs(matrix):
    """Decode literal ordered pairs without invoking a producer relation helper."""
    return [[{(a, b) for a, b in product(range(1, 5), repeat=2)
              if value & (1 << (4 * (a - 1) + b - 1))} for value in row]
            for row in matrix]


def _masks(relations):
    """Encode independently reconstructed relation sets for exact comparison."""
    return [[sum(1 << (4 * (a - 1) + b - 1) for a, b in relation)
             for relation in row] for row in relations]


def _state_word(domain):
    """A singleton gets digit 2; only the anchors mapping records a commitment."""
    marker = "2" if len(domain) == 1 else "1"
    return "".join(marker if color in domain else "0" for color in range(1, 5))


def _seed_state(seed):
    """Reconstruct initial state after the separately audited complete seed step."""
    source = seed["parent"] if seed["kind"] == "terminal" else seed["after"]
    return {"document": deepcopy(source["base"]["document"] if seed["kind"] == "terminal"
                                 else source["document"]),
            "relations": deepcopy(source["closure"]["relations"]),
            "domains": deepcopy(source["domains"]), "status": source["status"],
            "commitments": deepcopy(seed["commitments_after"])}


def _selection_context(scope):
    """Build scheduling metadata from the seed's already checked real geometry."""
    if scope["geometry"] is None:
        return None
    model = build_whole_lines(scope["geometry"])
    return model, current_segments(model), level_metadata(model)


def _current_selection(state, context):
    """Use immediate current domains, never archived or earlier chain colors."""
    sides = state["document"]["sides"]
    index, selected = _selection(sides, state["domains"], context)
    selected = deepcopy(selected)
    if type(selected.get("priority")) is tuple:
        selected["priority"] = list(selected["priority"])
    selected.update(side_id=sides[index], candidate_order=list(state["domains"][index]))
    return index, selected


def _stage(state, saved, index, symbol, *, rejection):
    """Independently prove one conditional stage from its immediate predecessor."""
    scoped._fields(saved, STAGE_FIELDS, "chain stage")
    domains = deepcopy(state["domains"])
    domains[index] = ([color for color in domains[index] if color != symbol]
                      if rejection else [symbol])
    old = _pairs(state["relations"])
    projected = [[{(a, b) for a, b in relation if a in domains[i] and b in domains[j]}
                  for j, relation in enumerate(row)] for i, row in enumerate(old)]
    scoped._same(saved["projected_relations"], _masks(projected),
                 "chain full predecessor relation projection")
    actual_domains = [[color for color in range(1, 5) if (color, color) in projected[i][i]]
                      for i in range(len(projected))]
    document = deepcopy(state["document"])
    sides = document["sides"]
    document["states"] = {side: _state_word(actual_domains[i]) for i, side in enumerate(sides)}
    if not rejection:
        document.setdefault("anchors", {})[sides[index]] = symbol
    scoped._same(saved["document"], document, "chain complete predecessor-based document")
    audit_saturation_contacts(document, saved["structural_outcome"])
    structural = _pairs(saved["structural_outcome"]["relations"])
    intersected = [[relation & structural[i][j] for j, relation in enumerate(row)]
                   for i, row in enumerate(projected)]
    intersection = _masks(intersected)
    scoped._same(saved["intersection"], intersection, "chain exact structural intersection")
    checked = audit_matrix_closure(intersection, saved["closure"])
    scoped._same(saved["domains"], checked["domains"], "chain closed domains")
    scoped._same(saved["status"], checked["status"], "chain closed status")
    if checked["status"] == "solved":
        colors = dict(zip(sides, (values[0] for values in checked["domains"])))
        require(all(colors[side] == color for side, color in document.get("anchors", {}).items())
                and all(edge["kind"] == "bridge" or colors[edge["left"]] != colors[edge["right"]]
                        for edge in document["lines"]), "chain complete witness violates real constraints")
    return checked


def audit_low_color_chain(record, expected_scope):
    """Replay seed and every new event, preserving the complete inductive proof.

    True commitments only accumulate on commits. A failed trial contributes
    its certified complement but no temporary anchor, document, or relation.
    Candidate mass strictly decreases per event; together with nonexpanding
    pair relations this rules out recorded cycles, not unsafe choices.
    """
    history._json_tree(record)
    scoped._fields(record, ("version", "seed_step", "step_limit", "initial_state", "events",
                           "final_state", "stop_reason", "oracle_feedback_to_producer",
                           "old_colors_read"), "continuation chain")
    scoped._strict_json({key: value for key, value in record.items() if key != "seed_step"})
    require(record["version"] == VERSION, "chain version differs")
    require(type(record["step_limit"]) is int and record["step_limit"] >= 0,
            "chain limit must be a literal nonnegative integer")
    require(record["oracle_feedback_to_producer"] is False and record["old_colors_read"] is False,
            "chain producer used an oracle or archived continuation")
    require(type(record["events"]) is list and len(record["events"]) <= record["step_limit"],
            "chain event count exceeds its declared limit")
    audit_low_color_step(record["seed_step"], expected_scope)
    current = _seed_state(record["seed_step"])
    scoped._fields(record["initial_state"], STATE_FIELDS, "chain initial state")
    scoped._same(record["initial_state"], current, "chain full certified seed state")
    initial_mass = sum(len(domain) for domain in current["domains"])
    context = _selection_context(expected_scope)
    commits = rejections = 0
    for number, event in enumerate(record["events"]):
        require(current["status"] == "underdetermined", "chain continues after a terminal state")
        scoped._fields(event, EVENT_FIELDS, "chain event")
        require(type(event["index"]) is int and event["index"] == number,
                "chain event index is not contiguous")
        before_mass = sum(len(domain) for domain in current["domains"])
        require(type(event["mass_before"]) is int and event["mass_before"] == before_mass,
                "chain preceding candidate mass differs")
        scoped._same(event["commitments_before"], current["commitments"],
                     "chain full predecessor commitments")
        index, selection = _current_selection(current, context)
        side, symbol = current["document"]["sides"][index], min(current["domains"][index])
        scoped._same(event["selection"], selection, "chain current scheduling decision")
        scoped._same(event["literal"], [side, symbol], "chain lowest surviving candidate")
        trial = _stage(current, event["trial"], index, symbol, rejection=False)
        if trial["status"] == "conflict":
            require(event["kind"] == "reject", "chain conflict trial was not rejected")
            after = _stage(current, event["after"], index, symbol, rejection=True)
            commitments = deepcopy(current["commitments"])
            claim = "refuted"
            rejections += 1
        else:
            require(event["kind"] == "commit", "chain surviving trial was not committed")
            scoped._same(event["after"], event["trial"], "chain commit must retain its exact trial")
            after = trial
            commitments = {**current["commitments"], side: symbol}
            claim = "complete-witness" if after["status"] == "solved" else "inconclusive"
            commits += 1
        scoped._same(event["commitments_after"], commitments, "chain monotone actual commitments")
        scoped._same(event["extension_claim"], claim, "chain event claim")
        next_state = {"document": deepcopy(event["after"]["document"]),
                      "relations": deepcopy(event["after"]["closure"]["relations"]),
                      "domains": deepcopy(after["domains"]), "status": after["status"],
                      "commitments": commitments}
        after_mass = sum(len(domain) for domain in next_state["domains"])
        require(type(event["mass_after"]) is int and event["mass_after"] == after_mass
                and after_mass < before_mass, "chain does not strictly decrease candidate mass")
        require(all(not (mask & ~current["relations"][i][j])
                    for i, row in enumerate(next_state["relations"]) for j, mask in enumerate(row)),
                "chain relation expanded beyond its predecessor")
        current = next_state
    scoped._fields(record["final_state"], STATE_FIELDS, "chain final state")
    scoped._same(record["final_state"], current, "chain exact reconstructed final state")
    if current["status"] in ("solved", "conflict"):
        reason = current["status"]
    else:
        require(current["status"] == "underdetermined"
                and len(record["events"]) == record["step_limit"],
                "chain omitted events before its declared limit")
        reason = "step-limit-exhausted"
    scoped._same(record["stop_reason"], reason, "chain stop reason")
    return {"passed": True, "scope_sha256": expected_scope["scope_sha256"],
            "status": current["status"], "domains": deepcopy(current["domains"]),
            "commitments": deepcopy(current["commitments"]), "new_events": len(record["events"]),
            "new_commits": commits, "new_rejections": rejections, "stop_reason": reason,
            "initial_mass": initial_mass, "final_mass": sum(len(domain) for domain in current["domains"]),
            "producer_calls": 0, "oracle_calls": 0,
            "scope": "Full seed and immediate-predecessor replay under one original graph; "
                     "incomplete surviving commitments still need separate raw-constraint extendibility checks."}
