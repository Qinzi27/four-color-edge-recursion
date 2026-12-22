"""Start the frozen nogood pipeline from a new raw graph and optional geometry.

Initialization has exactly zero decisions and zero hypothetical color trials.
Its proved initial phase is a zero-event history scope, not a prefix cut from
an already computed coloring. Current-state binary probes are followed by one
new low-color step and the existing continuation chain. All exact checking is
external and occurs only after the complete fresh output has been persisted.

The chain budget excludes the separate first step. Initial structural conflict
is preserved without inventing a nogood closure or a historical seed event.
"""

from scripts import quaternary_history_nogoods as history
from scripts.audit_quaternary_geometry import audit_geometry
from scripts.quaternary_nogood_chain import continue_low_color_chain
from scripts.quaternary_nogood_step import take_low_color_step
from scripts.quaternary_triangle_saturation_low_color import solve_triangle_saturation
from scripts.validate_quaternary_contacts_v2 import require
from scripts.validate_quaternary_history_nogoods import select_pairs


VERSION = "quaternary-nogood-fresh-v1"


def solve_fresh_nogood(raw, *, geometry=None, adapted=None, step_limit):
    """Produce one complete fresh experiment without prior colors or oracle input.

    Raw input contains only physical contact constraints and explicit initial
    anchors. Pair targets use the frozen current-side/low-color order and cap
    of 32; their nonrefuted outcomes remain inconclusive. Every selected pair
    is attempted against the same initial base, before any actual commitment.
    """
    require(type(step_limit) is int and step_limit >= 0,
            "fresh chain step_limit must be a nonnegative literal integer")
    history.scoped._strict_json(raw)
    require(type(raw) is dict and not raw.get("states") and not raw.get("equal_names")
            and "different_names" not in raw, "fresh input must contain no derived restrictions")
    require((geometry is None) == (adapted is None), "fresh geometry and adapter must be paired")
    if geometry is not None:
        history._same(adapted["contact_document"], raw, "fresh adapter raw input")
        audit_geometry(geometry, adapted)
    # These explicit zero budgets prevent a future event or target coloring
    # from ever being created during initialization, not merely from being kept.
    initialization = solve_triangle_saturation(raw, geometry=geometry,
                                               decision_limit=0, probe_limit=0)
    scope = history.make_history_scope(raw, initialization, 0, geometry, adapted)
    base = history.prepare_history_base(scope)
    selection = select_pairs(base)
    # Only this known geometric scheduler tuple needs JSON-array normalization.
    metadata = selection["selection"]
    if metadata is not None and type(metadata.get("priority")) is tuple:
        metadata["priority"] = list(metadata["priority"])
    probes, closure, first_step, chain = [], None, None, None
    if base["outcome"]["status"] != "conflict":
        probes = [history.probe_history_pair(base, pair) for pair in selection["pairs"]]
        learned = [probe for probe in probes if probe["status"] == "learned"]
        closure = history.propagate_history_nogoods(base, learned)
        first_step = take_low_color_step(closure)
        chain = continue_low_color_chain(first_step, step_limit=step_limit)
    result = {"version": VERSION, "base": base, "selection": selection, "probes": probes,
              "closure": closure, "first_step": first_step, "chain": chain,
              "step_limit": step_limit, "oracle_feedback_to_producer": False,
              "old_colors_read": False}
    # The separate checker reconstructs provenance and target coverage without
    # invoking any initialization, binary-probe, single-step or chain producer.
    from scripts.check_quaternary_nogood_fresh import audit_fresh_nogood
    audit_fresh_nogood(result, raw, geometry=geometry, adapted=adapted)
    return result
