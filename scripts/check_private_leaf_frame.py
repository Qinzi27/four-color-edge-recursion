"""Check the final map after both unmodified producers have been archived.

Exact DFS works directly on all real contacts. A second calculation joins
complete eight-vertex words to check the *entire* unary and binary support at
each saved phase. No candidate or choice is supplied to either producer.
"""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.exact_extendibility_oracle import solve_exact, verify_exact_result
from scripts.run_private_leaf_frame import (
    DEFAULT, MODES, artifact, canonical, load_plan, make_index, read_report,
    reference, require, same, write_new,
)

K = (1, 2, 3, 4)
PAIRS = tuple(product(K, repeat=2))
NAMES = "uvabycdz"


class Support:
    """Index complete local words by literal and by ordered endpoint pair."""

    def __init__(self, raw, mapping):
        self.sides = raw["sides"]
        self.edges = sorted({tuple(sorted((self.sides.index(e["left"]), self.sides.index(e["right"]))))
                             for e in raw["lines"] if e["kind"] == "separator"})
        self.part, self.words, self.blocks, self.allowed = {}, [], [], {}
        covered = set()
        ends = []
        for h, suffix in enumerate(("1", "2")):
            core = [mapping[v+suffix] for v in NAMES]
            leaves = [mapping["p_"+v+suffix] for v in NAMES]
            loc = [self.sides.index(v) for v in core]
            local_edges = [(loc.index(i), loc.index(j)) for i, j in self.edges if i in loc and j in loc]
            require(len(local_edges) == 11, "half size mismatch")
            covered.update(tuple(sorted((loc[i], loc[j]))) for i, j in local_edges)
            covered.update(tuple(sorted((i, self.sides.index(v)))) for i, v in zip(loc, leaves))
            ends.append(loc[:2])
            words = [w for w in product(K, repeat=8) if all(w[i] != w[j] for i, j in local_edges)]
            self.words.append(len(words))
            self.blocks.append([sum(1 << i for i, w in enumerate(words) if w[:2] == pair)
                                for pair in PAIRS])
            for pos, (x, leaf) in enumerate(zip(core, leaves)):
                self.part[x] = self.part[leaf] = h
                for c in K:
                    equal = sum(1 << i for i, w in enumerate(words) if w[pos] == c)
                    self.allowed[x, c] = equal
                    self.allowed[leaf, c] = ((1 << len(words)) - 1) ^ equal
        covered.update(tuple(sorted(pair)) for pair in product(*ends))
        require(len(covered) == 42 and covered == set(self.edges), "unaccounted raw constraints")
        self.leaves = {v for name, v in mapping.items() if name.startswith("p_")}
        self.partners = [[sum(block for pair, block in zip(PAIRS, self.blocks[1-h])
                              if set(p).isdisjoint(pair)) for p in PAIRS]
                         for h in (0, 1)]

    def project(self, pins):
        """Count all colorings and project their actual support to every pair.

        Each free leaf contributes exactly three completions for every core
        word. Within one half, require a *single* word supporting both literals.
        Across halves, require a compatible opposite block for the first literal.
        """
        valid = [(1 << n) - 1 for n in self.words]
        for v, c in pins.items():
            valid[self.part[v]] &= self.allowed[v, c]
        usable, counts = [], []
        for h in (0, 1):
            feasible = total = 0
            for block, neighbors in zip(self.blocks[h], self.partners[h]):
                other = (neighbors & valid[1-h]).bit_count()
                if other:
                    feasible |= block & valid[h]
                    total += other * (block & valid[h]).bit_count()
            usable.append(feasible)
            counts.append(total)
        require(counts[0] == counts[1], "opposite joins disagree")
        total = counts[0] * 3**len(self.leaves - pins.keys())
        local, cross = {}, {}
        for v in self.sides:
            h = self.part[v]
            for c in K:
                # Two different colors cannot both be assigned to a pinned leaf,
                # even if its parent could avoid both.
                mask = usable[h] & self.allowed[v, c] if pins.get(v, c) == c else 0
                local[v, c] = mask
                partners = 0
                for block, targets in zip(self.blocks[h], self.partners[h]):
                    if block & mask:
                        partners |= targets
                cross[v, c] = partners
        domains = {v: [c for c in K if local[v, c]] for v in self.sides}
        support = {}
        for i, j in combinations(range(len(self.sides)), 2):
            v, w = self.sides[i], self.sides[j]
            lookup = local if self.part[v] == self.part[w] else cross
            support[i, j] = sum(1 << (4*(a-1) + b-1) for a in domains[v] for b in domains[w]
                                if lookup[v, a] & local[w, b])
        return total, domains, support


def check_matrix(sides, projection, matrix, domains):
    """Check all true supports in both directions, with no use of producer masks."""
    _, true, pairs = projection
    for i, v in enumerate(sides):
        require(set(true[v]) <= set(domains[i]), "lost unary support at " + v)
        same(domains[i], [c for c in K if matrix[i][i] & (1 << (5*(c-1)))], "domain drift")
    for (i, j), supported in pairs.items():
        require(supported & ~matrix[i][j] == 0, "lost raw pair at " + sides[i] + "/" + sides[j])
        reverse = sum(1 << (4*(b-1)+a-1) for a, b in PAIRS if supported & (1 << (4*(a-1)+b-1)))
        require(reverse & ~matrix[j][i] == 0, "lost transposed support")
    return {"unary_supported": sum(map(len, true.values())),
            "unordered_pair_values_supported": sum(mask.bit_count() for mask in pairs.values()),
            "matrix_sha256": sha256(canonical(matrix).encode()).hexdigest()}


def audit(prefix, plan, report, start):
    """Verify the two saved trajectories, retaining hypotheses and pins separately."""
    from scripts.check_quaternary_nogood_ablation import audit_ablation
    adapted = plan["adapted"]
    raw = adapted["contact_document"]
    sides, initial = raw["sides"], raw["anchors"]
    names = {side: label for label, side in plan["mapping"].items()}
    atlas = Support(raw, plan["mapping"])
    report.update(proper_half_words=atlas.words, raw_edge_count=len(atlas.edges),
                  anchors=initial, side_order=sides, premises=[], modes={})
    cache = {}

    def deadline():
        """A soft budget is checked at saved phase boundaries and after replay."""
        if monotonic() - start > 1800:
            raise TimeoutError("offline deadline")

    def query(pins):
        """One literal DFS and full support projection per distinct raw premise."""
        deadline()
        key = tuple(sorted(pins.items()))
        if key not in cache:
            fixed = {sides.index(v): c for v, c in pins.items()}
            result = solve_exact(len(sides), atlas.edges, fixed, node_limit=1_000_000)
            verified = verify_exact_result(len(sides), atlas.edges, fixed, result)
            n = len(report["premises"])
            row = {"id": n, "pins": pins, "exact": result, "verification": verified}
            report["premises"].append(row)
            if result["status"] == "unknown":
                raise TimeoutError("DFS node budget")
            projection = atlas.project(pins)
            row["solutions"] = projection[0]
            row["true_domains"] = projection[1]
            require(verified["conclusive"] and (projection[0] > 0) == (result["status"] == "sat"),
                    "independent color checks disagree")
            cache[key] = n, projection
        return cache[key]

    def phase(pins, obj):
        """Every phase gets a support audit, even when two premises coincide."""
        n, support = query(pins)
        matrix = obj["relations"] if "relations" in obj else obj["closure"]["relations"]
        evidence = check_matrix(sides, support, matrix, obj["domains"])
        passive = {v: d[0] for v, d in zip(sides, obj["domains"]) if len(d) == 1 and v not in pins}
        return {"premise": n, "passive": passive, "status": obj["status"], **evidence}

    initial_index, base_support = query(initial)
    require(initial_index == 0 and base_support[0] > 0, "initial anchors have no extension")
    for mode in MODES:
        shard = read_report(artifact(prefix, mode))
        run = shard["result"]
        replay = audit_ablation(run, raw, geometry=adapted["geometry"], adapted=adapted)
        require(replay["passed"] and replay["mode"] == mode and run["step_limit"] == plan["step_limit"],
                "wrong saved run")
        arm = {"replay": replay, "producer_seconds": shard["seconds"], "first_loss": None,
               "events": [], "initial": phase(initial, run["base"]["outcome"])}
        report["modes"][mode] = arm
        require(run["closure"] is not None, "conflict on satisfiable frame")
        current = arm["closed"] = phase(initial, run["closure"])
        first = run["first_step"]
        events = ([] if first["kind"] == "terminal" else [first]) + run["chain"]["events"]
        commits = {}
        for number, event in enumerate(events, 1):
            same(event["commitments_before"], commits, "commitment ledger gap")
            v, c = event["literal"]
            pins = {**initial, **commits}
            require(v not in pins and c == min(event["selection"]["candidate_order"]),
                    "invalid proposed literal")
            trial = phase({**pins, v: c}, event["trial"])
            if event["kind"] == "commit":
                commits[v] = c
            else:
                require(report["premises"][trial["premise"]]["solutions"] == 0,
                        "refutation excluded a genuine solution")
            same(event["commitments_after"], commits, "unexpected actual commitments")
            after = phase({**initial, **commits}, event["after"])
            before_id, after_id = current["premise"], after["premise"]
            before = report["premises"][before_id]
            lost = before["solutions"] > 0 and not report["premises"][after_id]["solutions"]
            row = {"number": number, "kind": event["kind"], "literal": [names[v], c],
                   "selection": event["selection"], "true_support_before": before["true_domains"][v],
                   "claim": event["extension_claim"], "before": before_id,
                   "trial": trial, "after": after, "lost": lost}
            arm["events"].append(row)
            if lost and arm["first_loss"] is None:
                arm["first_loss"] = {"number": number, "witness": before_id, "unsat_tree": after_id}
            current = after
        final = run["chain"]["final_state"]
        arm["final_status"] = final["status"]
        if arm["first_loss"] is not None:
            report["status"] = "loss"
        elif final["status"] != "solved":
            report["status"] = "incomplete"
        else:
            colors = [d[0] for d in final["domains"]]
            require(all(len(d) == 1 for d in final["domains"])
                    and all(colors[i] != colors[j] for i, j in atlas.edges)
                    and all(colors[sides.index(v)] == c for v, c in {**initial, **commits}.items()),
                    "invalid final assignment")
            arm["final_colors"] = {names[v]: c for v, c in zip(sides, colors)}
        deadline()
    sequences = [[(row["kind"], row["literal"]) for row in report["modes"][mode]["events"]]
                 for mode in MODES]
    report["same_decisions"] = sequences[0] == sequences[1]
    report["phase_checks"] = sum(2 + 2*len(arm["events"]) for arm in report["modes"].values())


def main():
    """Read a bound two-shard index first. Never overwrite the output."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=Path, default=DEFAULT)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    prefix = args.prefix.resolve()
    out = args.output or artifact(prefix, "check")
    require(not out.exists(), "check output already exists")
    start = monotonic()
    index_path = artifact(prefix, "index")
    index = read_report(index_path)
    plan = load_plan(prefix)
    same(index, make_index(prefix, plan), "producer barrier")
    report = {"index": reference(index_path), "checker": reference(Path(__file__)),
              "dfs": reference(ROOT / "scripts/exact_extendibility_oracle.py"),
              "oracle_feedback": False, "status": "pending", "seed": None}
    try:
        audit(prefix, plan, report, start)
        same(index, make_index(prefix, plan), "changed shards")
        if report["status"] == "pending":
            report["status"] = "passed"
    except (TimeoutError, MemoryError) as exc:
        report.update(status="unknown", reason=type(exc).__name__)
    except (AssertionError, ValueError) as exc:
        # Preserve completed evidence. Keep host-specific diagnostics off disk.
        print("verification disagreement:", exc)
        report.update(status="disagreement", reason=type(exc).__name__)
    report["seconds"] = monotonic() - start
    write_new(out, report)
    print(report["status"], len(report.get("premises", [])), "premises", reference(out))
    return int(report["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
