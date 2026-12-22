"""Independently replay both arms of the initial-pair raw-start ablation.

The external raw graph binds zero-event initialization. A reconstructed capped
census is required even when trials are disabled, while the executed evidence
must match the declared arm exactly. Proof replay uses no producer or exact
oracle. It checks integrity, not general extendibility or coloring success.
"""

from scripts import quaternary_history_nogoods as history
from scripts import quaternary_scoped_nogoods as scoped
from scripts.check_quaternary_nogood_chain import audit_low_color_chain
from scripts.check_quaternary_nogood_fresh import _pair_selection, _zero_base
from scripts.check_quaternary_nogood_step import audit_low_color_step
from scripts.validate_quaternary_contacts_v2 import require


VERSION = "quaternary-nogood-initial-pair-ablation-v1"


def audit_ablation(record, raw, *, geometry=None, adapted=None):
    """Check mode, shared initialization/census, probe evidence and complete path.

    ``off`` requires no probe records and no learned closure records. ``on``
    requires every selected pair in order, including inconclusive attempts.
    Later event proofs follow the same checker and policy in both arms.
    """
    history._json_tree(record)
    scoped._fields(record, ("version", "mode", "base", "selection", "probes", "closure", "first_step",
                           "chain", "step_limit", "oracle_feedback_to_producer", "old_colors_read"),
                   "ablation complete run")
    require(record["version"] == VERSION, "ablation version differs")
    require(type(record["mode"]) is str and record["mode"] in ("on", "off"),
            "ablation mode must be the literal string on or off")
    require(type(record["step_limit"]) is int and record["step_limit"] >= 0,
            "ablation chain limit must be a literal nonnegative integer")
    require(record["oracle_feedback_to_producer"] is False and record["old_colors_read"] is False,
            "ablation producer used oracle feedback or future archived colors")
    scoped._strict_json(raw)
    require(type(raw) is dict and not raw.get("states") and not raw.get("equal_names")
            and "different_names" not in raw, "ablation raw input contains derived restrictions")
    require((geometry is None) == (adapted is None), "ablation geometry and adapter must be paired")
    scope = _zero_base(record["base"], raw, geometry, adapted)
    expected = _pair_selection(record["base"])
    scoped._strict_json(record["selection"])
    scoped._same(record["selection"], expected, "ablation complete ordered pair census")
    # The census is an opportunity measure, distinct from executed probes.
    # An off record cannot hide a shorter census or retain on-arm evidence.
    attempted = expected["pairs"] if record["mode"] == "on" else []
    require(type(record["probes"]) is list and len(record["probes"]) == len(attempted),
            "ablation probe coverage differs from declared mode and census")
    learned = []
    for pair, probe in zip(attempted, record["probes"]):
        require(type(probe) is dict and "pair" in probe and "base" in probe, "ablation malformed probe")
        scoped._same(probe["pair"], pair, "ablation probe order and target")
        history._same(probe["base"], record["base"], "ablation probe exact initial base")
        checked = history.verify_history_probe(probe, scope)
        require(checked["passed"] is True, "ablation conditional pair replay failed")
        if checked["status"] == "learned":
            learned.append(probe)
    initial = record["base"]["outcome"]["status"]
    first_kind, events, commits, rejections = None, 0, 0, 0
    if initial == "conflict":
        require(all(record[field] is None for field in ("closure", "first_step", "chain")),
                "initial conflict cannot fabricate later evidence")
        status, reason = "conflict", "initial-conflict"
    else:
        closed, first, chain = record["closure"], record["first_step"], record["chain"]
        require(type(closed) is dict and "base" in closed and "records" in closed,
                "ablation closure evidence missing")
        history._same(closed["base"], record["base"], "ablation closure exact initial base")
        history._same(closed["records"], learned, "ablation closure exact learned-probe subset")
        history.audit_history_nogoods(closed, scope)
        require(type(first) is dict and "parent" in first, "ablation first event evidence missing")
        history._same(first["parent"], closed, "ablation first event exact closure")
        audit_low_color_step(first, scope)
        require(type(chain) is dict and "seed_step" in chain and "step_limit" in chain,
                "ablation continuation evidence missing")
        history._same(chain["seed_step"], first, "ablation continuation exact first event")
        scoped._same(chain["step_limit"], record["step_limit"], "ablation continuation budget")
        continued = audit_low_color_chain(chain, scope)
        first_kind = first["kind"]
        events = int(first_kind != "terminal") + continued["new_events"]
        commits = int(first_kind == "commit") + continued["new_commits"]
        rejections = int(first_kind == "reject") + continued["new_rejections"]
        status, reason = continued["status"], continued["stop_reason"]
    # Preserve the fresh-checker result schema for existing offline summaries;
    # mode is the sole additional summary field.
    return {"passed": True, "mode": record["mode"], "scope_sha256": scope["scope_sha256"],
            "initial_status": initial, "final_status": status,
            "pair_probes": len(record["probes"]), "learned": len(learned),
            "inconclusive": len(record["probes"]) - len(learned), "truncated": expected["truncated"],
            "first_step_kind": first_kind, "new_events": events, "new_commits": commits,
            "new_rejections": rejections, "stop_reason": reason,
            "producer_calls": 0, "oracle_calls": 0,
            "scope": "Complete raw-start evidence replay including the first actual event; "
                     "certificate integrity does not establish extendibility or coloring success."}
