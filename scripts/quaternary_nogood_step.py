"""Take one low-color decision while retaining certified binary constraints.

The input is a fully checked archived-prefix nogood closure. Its entire matrix
is restricted by a hypothetical literal, intersected with a separately proved
structural result, and closed again. A nonconflicting trial is a real new
commitment, but remains inconclusive unless a complete coloring is exhibited.
One rejection ends this call; it never searches for a later successful color.

The parent proof and this single event establish inheritance only on the same
original graph with retained actual commitments. No temporary trial premise is
copied into a rejection's persistent state. This is deliberately not a general
multi-step solver or a new interpretation of the frozen history schema.
"""

from copy import deepcopy

from scripts.quaternary_contact_model import NameState
from scripts.quaternary_history_nogoods import audit_history_nogoods
from scripts.quaternary_low_color import _schedule_context, _select_side
from scripts.quaternary_nogood_closure import close_matrix, audit_matrix_closure
from scripts.quaternary_triangle_saturation_owned_contacts import propagate_owned_contacts


VERSION = "quaternary-history-nogood-single-step-v1"


def _project(matrix, domains):
    """Restrict every ordered pair, preserving all existing binary deletions."""
    return [[mask & sum(1 << (4 * (a - 1) + b - 1)
                        for a in domains[i] for b in domains[j])
             for j, mask in enumerate(row)] for i, row in enumerate(matrix)]


def _stage(parent, domains, literal=None):
    """Prove one conditional or rejected-color state without losing its matrix.

    State words encode only the supplied diagonal projection. Binary facts
    remain in ``projected_relations`` rather than being silently reconstructed
    from unary candidates. Existing logical EQ/NEQ fields remain exactly those
    already certified in the parent persistent document.
    """
    document = deepcopy(parent["base"]["document"])
    document["states"] = {side: NameState.from_candidates(values).to_quaternary()
                          for side, values in zip(document["sides"], domains)}
    if literal is not None:
        document.setdefault("anchors", {})[literal[0]] = literal[1]
    projected = _project(parent["closure"]["relations"], domains)
    structural = propagate_owned_contacts(document)
    intersection = [[left & right for left, right in zip(before, fresh)]
                    for before, fresh in zip(projected, structural["relations"])]
    closure = close_matrix(intersection)
    checked = audit_matrix_closure(intersection, closure)
    return {"document": document, "structural_outcome": structural,
            "projected_relations": projected, "intersection": intersection,
            "closure": closure, "domains": checked["domains"],
            "status": checked["status"]}


def take_low_color_step(parent):
    """Return exactly one terminal observation, rejection, or actual commitment.

    Scheduling uses current closed domains and the original geometry only.
    Parent future events are absent by the history-scope contract; no oracle
    result, target coloring, or user-supplied candidate is accepted here.
    """
    scope = parent["base"]["scope"]
    audit_history_nogoods(parent, scope)
    commitments = deepcopy(scope["commitments"])
    result = {"version": VERSION, "parent": deepcopy(parent),
              "selection": None, "literal": None, "trial": None, "after": None,
              "kind": "terminal", "commitments_before": commitments,
              "commitments_after": deepcopy(commitments),
              "extension_claim": ("complete-witness" if parent["status"] == "solved"
                                  else "refuted"),
              "oracle_feedback_to_producer": False, "old_colors_read": False}
    if parent["status"] == "underdetermined":
        document = parent["base"]["document"]
        context = _schedule_context(document, scope["geometry"])
        selection = _select_side(document["sides"], parent["domains"], context)
        # The frozen geometric scheduler has one native tuple; persisted
        # evidence is literal JSON and records that tuple as an array.
        if type(selection.get("priority")) is tuple:
            selection["priority"] = list(selection["priority"])
        selected = selection["side"]
        symbol = min(parent["domains"][selected])
        literal = [selection["side_id"], symbol]
        trial_domains = deepcopy(parent["domains"])
        trial_domains[selected] = [symbol]
        trial = _stage(parent, trial_domains, literal)
        result.update(selection=selection, literal=literal, trial=trial)
        if trial["status"] == "conflict":
            # A rejected trial contributes only its proved unary exclusion.
            # Rebuild from the parent, never the trial's document or matrix.
            remaining = deepcopy(parent["domains"])
            remaining[selected] = [color for color in remaining[selected] if color != symbol]
            result.update(kind="reject", after=_stage(parent, remaining),
                          extension_claim="refuted")
        else:
            result["commitments_after"][literal[0]] = symbol
            result.update(kind="commit", after=deepcopy(trial),
                          extension_claim=("complete-witness" if trial["status"] == "solved"
                                           else "inconclusive"))
    # Import locally so the independent checker never needs to import or call
    # this producer, including its projection/intersection implementation.
    from scripts.check_quaternary_nogood_step import audit_low_color_step
    audit_low_color_step(result, scope)
    return result
