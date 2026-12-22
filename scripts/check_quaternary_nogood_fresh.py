"""Replay a complete fresh nogood run from externally bound raw constraints.

Initialization is a zero-event computation, not an archived prefix cut from a
future coloring. All selected pair attempts are checked in independently
reconstructed order, then their learned subset is bound to the retained
closure, first actual event and full continuation. No production helper or
exact oracle is called. Separate raw-edge audits must judge extendibility.
"""

from copy import deepcopy

from fourcolor.global_restart import current_segments
from fourcolor.level_sides import level_metadata
from fourcolor.whole_lines import build_whole_lines
from scripts import quaternary_history_nogoods as history
from scripts import quaternary_scoped_nogoods as scoped
from scripts.audit_quaternary_low_color import _selection
from scripts.check_quaternary_nogood_chain import audit_low_color_chain
from scripts.check_quaternary_nogood_step import audit_low_color_step
from scripts.validate_quaternary_contacts_v2 import require


VERSION = "quaternary-nogood-fresh-v1"
PAIR_LIMIT = 32


def _pair_selection(base):
    """Enumerate by chosen color, other side, other color instead of producer sort.

    Matrix directions retain the original side order even when the selected
    side is the right endpoint. The frozen geometric priority convention is
    shared; candidate-pair generation and cap coverage are reconstructed here.
    """
    outcome, sides = base["outcome"], base["document"]["sides"]
    if outcome["status"] != "underdetermined":
        return {"next_side": None, "selection": None, "available_pairs": 0,
                "truncated": False, "pairs": []}
    geometry, context = base["scope"]["geometry"], None
    if geometry is not None:
        model = build_whole_lines(geometry)
        context = model, current_segments(model), level_metadata(model)
    selected, metadata = _selection(sides, outcome["domains"], context)
    metadata = deepcopy(metadata)
    if type(metadata.get("priority")) is tuple:
        metadata["priority"] = list(metadata["priority"])
    anchors, all_pairs = base["document"].get("anchors", {}), []
    for selected_color in outcome["domains"][selected]:
        for other, other_side in enumerate(sides):
            if (other == selected or sides[selected] in anchors or other_side in anchors
                    or len(outcome["domains"][selected]) < 2 or len(outcome["domains"][other]) < 2):
                continue
            for other_color in outcome["domains"][other]:
                i, j = sorted((selected, other))
                a, b = ((selected_color, other_color) if selected == i
                        else (other_color, selected_color))
                if outcome["relations"][i][j] & (1 << (4 * (a - 1) + b - 1)):
                    all_pairs.append([[sides[i], a], [sides[j], b]])
    return {"next_side": sides[selected], "selection": metadata,
            "available_pairs": len(all_pairs), "truncated": len(all_pairs) > PAIR_LIMIT,
            "pairs": all_pairs[:PAIR_LIMIT]}


def _zero_base(base, raw, geometry, adapted):
    """Bind the full original input and prove a truly zero-event initialization."""
    history._base(base)
    scope, run = base["scope"], base["scope"]["prefix"]["run"]
    history._same(scope["original_input"], raw, "fresh external original input")
    history._same(scope["geometry"], geometry, "fresh external geometry")
    history._same(scope["adapted"], adapted, "fresh external adapter")
    scoped._same(scope["event_count"], 0, "fresh initialization event count")
    scoped._same(scope["commitments"], {}, "fresh initialization actual commitments")
    scoped._same(scope["assumptions"], {}, "fresh initialization temporary assumptions")
    for field in ("decision_limit", "probe_limit", "choices", "probes", "rejections",
                  "backtracks", "final_phase"):
        scoped._same(run[field], 0, "fresh zero initialization " + field)
    scoped._same(run["events"], [], "fresh initialization has future events")
    require(len(run["phases"]) == 1 and run["phases"][0]["kind"] == "main",
            "fresh initialization must have exactly one main phase")
    # History prefixes ordinarily retain a digest of a larger source envelope.
    # A fresh zero-budget run must instead name this complete zero-event body.
    history._same(scope["source_envelope_sha256"], history._digest(scope["prefix"]),
                  "fresh source must be its complete zero-event envelope")
    return scope


def audit_fresh_nogood(record, raw, *, geometry=None, adapted=None):
    """Check raw initialization, every pair attempt and the complete actual path.

    ``passed`` means evidence and policy integrity. In particular, a preserved
    initial structural conflict is a valid saved observation, not success at
    coloring. All exact initialization, deletion and step-safety obligations
    belong to the separate offline audit of original raw constraints.
    """
    history._json_tree(record)
    scoped._fields(record, ("version", "base", "selection", "probes", "closure", "first_step",
                           "chain", "step_limit", "oracle_feedback_to_producer", "old_colors_read"),
                   "fresh complete run")
    require(record["version"] == VERSION, "fresh version differs")
    require(type(record["step_limit"]) is int and record["step_limit"] >= 0,
            "fresh chain limit must be a literal nonnegative integer")
    require(record["oracle_feedback_to_producer"] is False and record["old_colors_read"] is False,
            "fresh producer used oracle feedback or future archived colors")
    scoped._strict_json(raw)
    require(type(raw) is dict and not raw.get("states") and not raw.get("equal_names")
            and "different_names" not in raw, "fresh raw input contains derived restrictions")
    require((geometry is None) == (adapted is None), "fresh geometry and adapter must be paired")
    scope = _zero_base(record["base"], raw, geometry, adapted)
    expected = _pair_selection(record["base"])
    scoped._strict_json(record["selection"])
    scoped._same(record["selection"], expected, "fresh complete ordered pair census")
    require(type(record["probes"]) is list and len(record["probes"]) == len(expected["pairs"]),
            "fresh probe coverage differs from declared candidate census")
    learned = []
    for pair, probe in zip(expected["pairs"], record["probes"]):
        require(type(probe) is dict and "pair" in probe and "base" in probe, "fresh malformed probe")
        scoped._same(probe["pair"], pair, "fresh probe order and target")
        history._same(probe["base"], record["base"], "fresh probe exact initial base")
        checked = history.verify_history_probe(probe, scope)
        require(checked["passed"] is True, "fresh conditional pair replay failed")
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
                "fresh closure evidence missing")
        history._same(closed["base"], record["base"], "fresh closure exact initial base")
        history._same(closed["records"], learned, "fresh closure exact learned-probe subset")
        history.audit_history_nogoods(closed, scope)
        require(type(first) is dict and "parent" in first, "fresh first event evidence missing")
        history._same(first["parent"], closed, "fresh first event exact closure")
        audit_low_color_step(first, scope)
        require(type(chain) is dict and "seed_step" in chain and "step_limit" in chain,
                "fresh continuation evidence missing")
        history._same(chain["seed_step"], first, "fresh continuation exact first event")
        scoped._same(chain["step_limit"], record["step_limit"], "fresh continuation budget")
        continued = audit_low_color_chain(chain, scope)
        first_kind = first["kind"]
        events = int(first_kind != "terminal") + continued["new_events"]
        commits = int(first_kind == "commit") + continued["new_commits"]
        rejections = int(first_kind == "reject") + continued["new_rejections"]
        status, reason = continued["status"], continued["stop_reason"]
    return {"passed": True, "scope_sha256": scope["scope_sha256"],
            "initial_status": initial, "final_status": status,
            "pair_probes": len(record["probes"]), "learned": len(learned),
            "inconclusive": len(record["probes"]) - len(learned), "truncated": expected["truncated"],
            "first_step_kind": first_kind, "new_events": events, "new_commits": commits,
            "new_rejections": rejections, "stop_reason": reason,
            "producer_calls": 0, "oracle_calls": 0,
            "scope": "Complete raw-start evidence replay including the first actual event; "
                     "certificate integrity does not establish extendibility or coloring success."}
