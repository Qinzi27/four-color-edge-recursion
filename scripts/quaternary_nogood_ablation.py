"""Compare initial binary trials on/off through one identical raw-start core.

Both modes initialize with zero decisions and zero hypothetical color trials,
record the same capped candidate census, and use the same closure, first-step
and continuation code. The sole intervention is whether the initial binary
pair probes are executed. ``off`` still computes the census so candidate
availability is comparable; it does not claim to remove every form of trial
from the later low-color policy. Exact checking belongs to the offline runner.
"""

from scripts import quaternary_history_nogoods as history
from scripts.audit_quaternary_geometry import audit_geometry
from scripts.quaternary_nogood_chain import continue_low_color_chain
from scripts.quaternary_nogood_step import take_low_color_step
from scripts.quaternary_triangle_saturation_low_color import solve_triangle_saturation
from scripts.validate_quaternary_contacts_v2 import require
from scripts.validate_quaternary_history_nogoods import select_pairs


VERSION = "quaternary-nogood-initial-pair-ablation-v1"


def solve_ablation(raw, *, geometry=None, adapted=None, step_limit, mode):
    """Produce one raw-start path with initial pair trials either ``on`` or ``off``.

    Inputs, zero initialization budgets, candidate order/cap, low-color policy
    and chain limit have identical meanings in both modes. No prior coloring,
    archived future history, or exact-oracle result is accepted as a parameter.
    The chain budget excludes the separately recorded first actual step.
    """
    require(type(mode) is str and mode in ("on", "off"),
            "ablation mode must be the literal string on or off")
    require(type(step_limit) is int and step_limit >= 0,
            "ablation chain step_limit must be a nonnegative literal integer")
    history.scoped._strict_json(raw)
    require(type(raw) is dict and not raw.get("states") and not raw.get("equal_names")
            and "different_names" not in raw, "ablation input must contain no derived restrictions")
    require((geometry is None) == (adapted is None), "ablation geometry and adapter must be paired")
    if geometry is not None:
        history._same(adapted["contact_document"], raw, "ablation adapter raw input")
        audit_geometry(geometry, adapted)
    # Initialization cannot generate a future color in either arm. Its full
    # zero-event envelope, rather than a cut from a later run, binds provenance.
    initialization = solve_triangle_saturation(raw, geometry=geometry,
                                               decision_limit=0, probe_limit=0)
    scope = history.make_history_scope(raw, initialization, 0, geometry, adapted)
    base = history.prepare_history_base(scope)
    selection = select_pairs(base)
    metadata = selection["selection"]
    if metadata is not None and type(metadata.get("priority")) is tuple:
        metadata["priority"] = list(metadata["priority"])
    probes, closure, first_step, chain = [], None, None, None
    if base["outcome"]["status"] != "conflict":
        # This is the only mode-dependent operation. In off mode the empty
        # learned ledger enters the exact same persistent-matrix pipeline.
        if mode == "on":
            probes = [history.probe_history_pair(base, pair) for pair in selection["pairs"]]
        learned = [probe for probe in probes if probe["status"] == "learned"]
        closure = history.propagate_history_nogoods(base, learned)
        first_step = take_low_color_step(closure)
        chain = continue_low_color_chain(first_step, step_limit=step_limit)
    result = {"version": VERSION, "mode": mode, "base": base, "selection": selection,
              "probes": probes, "closure": closure, "first_step": first_step, "chain": chain,
              "step_limit": step_limit, "oracle_feedback_to_producer": False,
              "old_colors_read": False}
    # Evidence replay has no producer or exact-oracle calls; offline raw-edge
    # checks remain necessary to judge safety of the actual color commitments.
    from scripts.check_quaternary_nogood_ablation import audit_ablation
    audit_ablation(result, raw, geometry=geometry, adapted=adapted)
    return result
