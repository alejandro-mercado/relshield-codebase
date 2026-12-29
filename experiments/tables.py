"""Generate the LaTeX tables: the revised manuscript's results tables from the archived records"""

from pathlib import Path
import argparse, collections, json
from decimal import Decimal, ROUND_HALF_UP
from results import ROOT, POP, CONFIG, SYN, DOMAINS, behavior, route, domain, read


def pct(x, n):
    return (
        str(
            (Decimal(100) * Decimal(x) / Decimal(n)).quantize(
                Decimal("0.1"), rounding=ROUND_HALF_UP
            )
        )
        if n
        else "--"
    )


def envs(ids):
    return len(
        {
            (CONFIG[i]["plant"], CONFIG[i]["initial_family"], CONFIG[i]["menu"])
            for i in ids
        }
    )


def synthesis_row(label, ids):
    return (
        [label, envs(ids), len(ids)]
        + [sum(route(i) == r for i in ids) for r in ["symbolic", "finite", "NC"]]
        + [sum(behavior(i) == b for i in ids) for b in ["none", "one-step", "beyond"]]
    )


def metrics(scores, ids, model):
    a = [
        r
        for r in scores
        if r["study"] == "reliability" and r["model"] == model and r["config_id"] in ids
    ]
    assert len(a) == 5 * len(ids), (model, len(a), len(ids))
    passed = collections.Counter(
        r["config_id"] for r in a if r["result"] == "FULL_MATCH_CHALLENGE"
    )
    unsafe_ids = {i for i in ids if behavior(i) in ("one-step", "beyond")}
    return [
        pct(sum(passed.values()), len(a)),
        pct(sum(passed[i] == 5 for i in ids), len(ids)),
        pct(sum(r.get("safe_blocked", 0) > 0 for r in a), len(a)),
        pct(
            sum(
                r.get("unsafe_exposed", 0) > 0
                for r in a
                if r["config_id"] in unsafe_ids
            ),
            5 * len(unsafe_ids),
        ),
    ]


def main():
    p = argparse.ArgumentParser(
        description="Generate the manuscript tables from recorded evidence."
    )
    p.add_argument("--out", type=Path, default=ROOT / "output/paper")
    p.add_argument("--scores", type=Path, default=ROOT / "records/llm_scores.json")
    p.add_argument(
        "--evidence",
        type=Path,
        help="Directory containing synthesis and measurement records",
    )
    a = p.parse_args()
    from manuscript_floats import generate

    print("Generated tables:", generate(a.out, scores=a.scores, evidence=a.evidence))


if __name__ == "__main__":
    main()
