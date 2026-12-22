"""Replay one low-color trial while retaining every proved binary restriction.

This checker reconstructs literal relation sets and the full projected contact
document independently of the step producer. The existing raw-history and
structural-certificate auditors establish the old premises; no producer,
detector, relation composer, or exact-search oracle is called by this module.
The geometric priority helper is shared and checks scheduling convention only.
An accepted incomplete trial remains inconclusive about global extendibility.
"""

from copy import deepcopy
from itertools import product

from fourcolor.global_restart import current_segments
from fourcolor.level_sides import level_metadata
from fourcolor.whole_lines import build_whole_lines
from scripts import quaternary_history_nogoods as history
from scripts import quaternary_scoped_nogoods as scoped
from scripts.audit_quaternary_low_color import _selection
from scripts.check_quaternary_triangle_saturation import audit_saturation_contacts
from scripts.quaternary_nogood_closure import audit_matrix_closure
from scripts.validate_quaternary_contacts_v2 import require


VERSION = "quaternary-history-nogood-single-step-v1"
STAGE_FIELDS = ("document", "structural_outcome", "projected_relations",
                "intersection", "closure", "domains", "status")


def _literal_relations(matrix):
    """Decode ordered pairs without any producer bit-clear or transpose helper."""
    return [[{(a, b) for a, b in product(range(1, 5), repeat=2)
              if mask & (1 << (4 * (a - 1) + b - 1))} for mask in row]
            for row in matrix]


def _encoded_relations(relations):
    """Encode independently derived sets for complete saved-evidence equality."""
    return [[sum(1 << (4 * (a - 1) + b - 1) for a, b in pairs)
             for pairs in row] for row in relations]


def _domain_word(values):
    """Represent a derived domain; an actual anchor lives only in anchors."""
    marker = "2" if len(values) == 1 else "1"
    return "".join(marker if color in values else "0" for color in range(1, 5))


def _expected_selection(parent):
    """Rebuild the frozen current-state schedule, without future history colors."""
    scope = parent["base"]["scope"]
    sides = parent["base"]["document"]["sides"]
    geometry = scope["geometry"]
    context = None
    if geometry is not None:
        model = build_whole_lines(geometry)
        context = model, current_segments(model), level_metadata(model)
    index, selected = _selection(sides, parent["domains"], context)
    selected = deepcopy(selected)
    # The native geometric priority tuple is normalized only in this known
    # producer metadata slot, just as it is in a saved historical event.
    if type(selected.get("priority")) is tuple:
        selected["priority"] = list(selected["priority"])
    selected.update(side_id=sides[index], candidate_order=list(parent["domains"][index]))
    return index, selected


def _audit_stage(parent, stage, side_index, symbol, *, rejection):
    """Rebuild a trial or its complement from the same checked parent matrix.

    Every pair is retained unless either endpoint violates the newly declared
    one-side restriction. Other relations are never regenerated from domains.
    After independent structural replay, literal set intersection preserves
    both constraint sources before the saved relation-closure proof is checked.
    """
    scoped._fields(stage, STAGE_FIELDS, "single-step stage")
    domains = deepcopy(parent["domains"])
    domains[side_index] = ([color for color in domains[side_index] if color != symbol]
                           if rejection else [symbol])
    current = _literal_relations(parent["closure"]["relations"])
    projected = [[{(a, b) for a, b in pairs if a in domains[i] and b in domains[j]}
                  for j, pairs in enumerate(row)] for i, row in enumerate(current)]
    projected_matrix = _encoded_relations(projected)
    scoped._same(stage["projected_relations"], projected_matrix,
                 "single-step exact inherited-pair projection")
    # Read canonical domains from the projected diagonal. A derived singleton
    # never becomes an actual commitment merely because its state is projected.
    projected_domains = [[a for a in range(1, 5) if (a, a) in projected[i][i]]
                         for i in range(len(projected))]
    document = deepcopy(parent["base"]["document"])
    sides = document["sides"]
    document["states"] = {side: _domain_word(projected_domains[i])
                          for i, side in enumerate(sides)}
    if not rejection:
        document.setdefault("anchors", {})[sides[side_index]] = symbol
    scoped._same(stage["document"], document, "single-step complete stage document")
    audit_saturation_contacts(document, stage["structural_outcome"])
    structural = _literal_relations(stage["structural_outcome"]["relations"])
    combined = [[pairs & structural[i][j] for j, pairs in enumerate(row)]
                for i, row in enumerate(projected)]
    intersection = _encoded_relations(combined)
    scoped._same(stage["intersection"], intersection,
                 "single-step exact inherited/structural intersection")
    checked = audit_matrix_closure(intersection, stage["closure"])
    scoped._same(stage["domains"], checked["domains"], "single-step closed domains")
    scoped._same(stage["status"], checked["status"], "single-step closed status")
    if checked["status"] == "solved":
        colors = dict(zip(sides, (values[0] for values in checked["domains"])))
        require(all(colors[side] == color for side, color in document.get("anchors", {}).items())
                and all(line["kind"] == "bridge" or colors[line["left"]] != colors[line["right"]]
                        for line in document["lines"]),
                "single-step complete witness violates actual constraints")
    return checked


def audit_low_color_step(record, expected_scope):
    """Audit the one-event extension without recomputing or selecting evidence.

    The complete parent, including every scoped refutation, stays attached.
    Actual commitments are monotone on commit and unchanged on rejection.
    A rejection discharges its trial anchor and all trial-only consequences;
    only the certified complement is added to the persistent parent state.
    ``passed`` denotes certificate integrity, never exact extendibility.
    """
    history._json_tree(record)
    scoped._fields(record, ("version", "parent", "selection", "literal", "trial", "after",
                           "kind", "commitments_before", "commitments_after", "extension_claim",
                           "oracle_feedback_to_producer", "old_colors_read"), "single-step record")
    scoped._strict_json({key: value for key, value in record.items() if key != "parent"})
    require(record["version"] == VERSION, "single-step version differs")
    require(record["oracle_feedback_to_producer"] is False and record["old_colors_read"] is False,
            "single-step producer used forbidden oracle or archived colors")
    parent = record["parent"]
    history.audit_history_nogoods(parent, expected_scope)
    before = deepcopy(parent["base"]["scope"]["commitments"])
    scoped._same(record["commitments_before"], before, "single-step actual prior commitments")
    if parent["status"] in ("solved", "conflict"):
        require(record["kind"] == "terminal", "terminal parent attempted a new event")
        require(all(record[field] is None for field in ("selection", "literal", "trial", "after")),
                "terminal single-step record contains a fabricated trial")
        scoped._same(record["commitments_after"], before, "terminal commitments")
        claim = "complete-witness" if parent["status"] == "solved" else "refuted"
        scoped._same(record["extension_claim"], claim, "terminal extension claim")
        final_status, final_domains = parent["status"], parent["domains"]
    else:
        require(parent["status"] == "underdetermined", "invalid parent status")
        index, selection = _expected_selection(parent)
        scoped._same(record["selection"], selection, "single-step current selection")
        side, symbol = parent["base"]["document"]["sides"][index], min(parent["domains"][index])
        scoped._same(record["literal"], [side, symbol], "single-step minimum current candidate")
        trial = _audit_stage(parent, record["trial"], index, symbol, rejection=False)
        if trial["status"] == "conflict":
            require(record["kind"] == "reject", "refuted trial was not rejected")
            after = _audit_stage(parent, record["after"], index, symbol, rejection=True)
            scoped._same(record["commitments_after"], before, "rejection leaked a trial commitment")
            scoped._same(record["extension_claim"], "refuted", "rejection claim")
        else:
            require(record["kind"] == "commit", "unrefuted trial was not committed")
            scoped._same(record["after"], record["trial"], "commit must retain exactly its trial")
            after = trial
            scoped._same(record["commitments_after"], {**before, side: symbol},
                         "single-step monotone actual commitment")
            claim = "complete-witness" if trial["status"] == "solved" else "inconclusive"
            scoped._same(record["extension_claim"], claim, "commit extension claim")
        final_status, final_domains = after["status"], after["domains"]
    return {"passed": True, "kind": record["kind"], "literal": deepcopy(record["literal"]),
            "scope_sha256": expected_scope["scope_sha256"],
            "commitments_before": before, "commitments_after": deepcopy(record["commitments_after"]),
            "status": final_status, "domains": deepcopy(final_domains),
            "producer_calls": 0, "oracle_calls": 0,
            "scope": "One checked event under the original premises plus actual retained commitments; "
                     "nonconflicting incomplete commitment is inconclusive about extendibility."}
