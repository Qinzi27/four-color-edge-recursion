"""Continue certified low-color states through a finite sequence of new events.

The root is one complete, independently checked single-step record. Every later
event retains the current full relation matrix and adds only an actual low-color
commitment or a proved one-color rejection. A flat ledger records all events;
it does not impersonate a frozen historical scope or embed its root repeatedly.

Each event strictly decreases the sum of candidate-domain sizes. This supplies
a finite progress measure, not a proof that every input reaches a coloring:
conflict and step-limit exhaustion remain separate terminal observations.
"""

from copy import deepcopy

from scripts.check_quaternary_nogood_step import audit_low_color_step
from scripts.quaternary_contact_model import NameState
from scripts.quaternary_low_color import _schedule_context, _select_side
from scripts.quaternary_nogood_closure import audit_matrix_closure, close_matrix
from scripts.quaternary_triangle_saturation_owned_contacts import propagate_owned_contacts
from scripts.validate_quaternary_contacts_v2 import require


VERSION = "quaternary-nogood-continuation-chain-v1"


def _seed_state(seed_step):
    """Extract the actual retained state after the already checked seed event."""
    if seed_step["kind"] == "terminal":
        parent = seed_step["parent"]
        document = parent["base"]["document"]
        relations = parent["closure"]["relations"]
        domains, status = parent["domains"], parent["status"]
    else:
        stage = seed_step["after"]
        document, relations = stage["document"], stage["closure"]["relations"]
        domains, status = stage["domains"], stage["status"]
    return {"document": deepcopy(document), "relations": deepcopy(relations),
            "domains": deepcopy(domains), "status": status,
            "commitments": deepcopy(seed_step["commitments_after"])}


def _stage(state, domains, literal=None):
    """Project current pair constraints, add structural evidence, and close.

    Unary state words are an interface to the frozen structural propagator.
    The separate complete matrix keeps all previously certified joint facts,
    including facts that cannot be represented by unary candidate lists.
    """
    projected = [[mask & sum(1 << (4 * (a - 1) + b - 1)
                            for a in domains[i] for b in domains[j])
                  for j, mask in enumerate(row)] for i, row in enumerate(state["relations"])]
    document = deepcopy(state["document"])
    document["states"] = {side: NameState.from_candidates(values).to_quaternary()
                          for side, values in zip(document["sides"], domains)}
    if literal is not None:
        document.setdefault("anchors", {})[literal[0]] = literal[1]
    structural = propagate_owned_contacts(document)
    intersection = [[old & fresh for old, fresh in zip(left, right)]
                    for left, right in zip(projected, structural["relations"])]
    closure = close_matrix(intersection)
    checked = audit_matrix_closure(intersection, closure)
    return {"document": document, "structural_outcome": structural,
            "projected_relations": projected, "intersection": intersection,
            "closure": closure, "domains": checked["domains"], "status": checked["status"]}


def _after_state(stage, commitments):
    """Keep a state snapshot distinct from its trial/event evidence objects."""
    return {"document": deepcopy(stage["document"]),
            "relations": deepcopy(stage["closure"]["relations"]),
            "domains": deepcopy(stage["domains"]), "status": stage["status"],
            "commitments": deepcopy(commitments)}


def continue_low_color_chain(seed_step, *, step_limit):
    """Continue the current state without restarting, oracle advice, or rollback.

    Rejections count as events and allow the following iteration to use the
    updated current domains. Incomplete accepted trials remain inconclusive;
    the saved independent checker and subsequent offline oracle have separate
    roles. A zero event budget returns the exact already retained seed state.
    """
    require(type(step_limit) is int and step_limit >= 0,
            "chain step_limit must be a nonnegative literal integer")
    scope = seed_step["parent"]["base"]["scope"]
    audit_low_color_step(seed_step, scope)
    state = _seed_state(seed_step)
    initial = deepcopy(state)
    events = []
    # Geometry and physical side order never change in this chain. Build the
    # validated scheduling context once; each choice still reads current domains.
    context = (_schedule_context(state["document"], scope["geometry"])
               if state["status"] == "underdetermined" and step_limit else None)
    while state["status"] == "underdetermined" and len(events) < step_limit:
        selection = _select_side(state["document"]["sides"], state["domains"], context)
        if type(selection.get("priority")) is tuple:
            selection["priority"] = list(selection["priority"])
        selected = selection["side"]
        color = min(state["domains"][selected])
        literal = [selection["side_id"], color]
        trial_domains = deepcopy(state["domains"])
        trial_domains[selected] = [color]
        trial = _stage(state, trial_domains, literal)
        commitments = deepcopy(state["commitments"])
        if trial["status"] == "conflict":
            # Only the unary complement is discharged from a failed trial.
            # Its anchor and other hypothetical consequences never persist.
            remaining = deepcopy(state["domains"])
            remaining[selected] = [value for value in remaining[selected] if value != color]
            after = _stage(state, remaining)
            kind, claim = "reject", "refuted"
        else:
            after = deepcopy(trial)
            commitments[literal[0]] = color
            kind = "commit"
            claim = "complete-witness" if after["status"] == "solved" else "inconclusive"
        next_state = _after_state(after, commitments)
        mass_before = sum(len(values) for values in state["domains"])
        mass_after = sum(len(values) for values in next_state["domains"])
        require(mass_after < mass_before, "chain event did not strictly reduce domain mass")
        require(all(new & ~old == 0 for previous, current in
                    zip(state["relations"], next_state["relations"])
                    for old, new in zip(previous, current)), "chain relation expanded")
        events.append({"index": len(events), "selection": selection, "literal": literal,
                       "kind": kind, "trial": trial, "after": after,
                       "commitments_before": deepcopy(state["commitments"]),
                       "commitments_after": deepcopy(commitments),
                       "mass_before": mass_before, "mass_after": mass_after,
                       "extension_claim": claim})
        state = next_state
    reason = state["status"] if state["status"] != "underdetermined" else "step-limit-exhausted"
    result = {"version": VERSION, "seed_step": deepcopy(seed_step), "step_limit": step_limit,
              "initial_state": initial, "events": events, "final_state": deepcopy(state),
              "stop_reason": reason, "oracle_feedback_to_producer": False,
              "old_colors_read": False}
    # The checker imports neither this module nor its helpers. A local import
    # keeps that dependency direction explicit and permits guard-based tests.
    from scripts.check_quaternary_nogood_chain import audit_low_color_chain
    audit_low_color_chain(result, scope)
    return result
