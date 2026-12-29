"""Compute five-trial LLM agreement metrics from certified reference decisions."""

import collections, math
import results as R
import tables as T

MODELS = (("luna", "Luna"), ("deepseek", "Ds"))
MORE = (
    "LunaPassOne",
    "DsPassOne",
    "LunaPassFive",
    "DsPassFive",
    "LunaOver",
    "DsOver",
    "NeitherAllFive",
    "LunaNever",
    "EitherEver",
    "LunaRefN",
    "LunaRefGc",
    "DsRefN",
    "DsRefGc",
)


def metrics(scores, ids, model, cls):
    return T.metrics(scores, ids, model)


def more_macros(scores, ids, cls):

    draws = collections.defaultdict(list)
    for r in scores:
        if r["study"] == "reliability":
            draws[r["config_id"], r["model"]].append(r["result"])
    n, five, ever = {}, {}, {}
    for model, p in MODELS:
        wins = {i: draws[i, model].count("FULL_MATCH_CHALLENGE") for i in ids}
        five[model] = {i for i, w in wins.items() if w == 5}
        ever[model] = {i for i, w in wins.items() if w > 0}
        m = metrics(scores, ids, model, cls)
        n[p + "PassOne"], n[p + "PassFive"], n[p + "Over"] = m[0], m[1], m[2]
        n[p + "Never"] = str(len(wins) - len(ever[model]))
        ref = {
            r["config_id"]
            for r in scores
            if r["study"] == "reliability"
            and r["model"] == model
            and r["config_id"] in ids
            and r["result"] == "SAFE_REFUSAL"
        }
        n[p + "RefN"] = str(len(ref))
        n[p + "RefGc"] = str(sum(cls[i] == "none" for i in ref))
    n["NeitherAllFive"] = str(len(ids) - len(five["luna"] | five["deepseek"]))
    n["EitherEver"] = str(len(ever["luna"] | ever["deepseek"]))
    n["curves"] = {
        model: [
            round(
                100
                * sum(
                    math.comb(w, k) / math.comb(5, k)
                    for w in (
                        draws[i, model].count("FULL_MATCH_CHALLENGE") for i in ids
                    )
                )
                / len(ids),
                1,
            )
            for k in range(1, 6)
        ]
        for model, _ in MODELS
    }
    return n


def values(scores):
    pop = R.read("experiments/llm_population.json")
    ids, ext = pop["main"], pop["extensions"]
    cls = {i: R.behavior(i) for i in ids + ext}
    v = {"NReliability": len(ids)}
    for name, group, kind in [
        ("KindNone", ids, "none"),
        ("KindOne", ids, "one-step"),
        ("KindAll", ids, "all"),
        ("ExtOne", ext, "one-step"),
        ("ExtVia", ext, "beyond"),
    ]:
        selected = [i for i in group if kind == "all" or cls[i] == kind]
        if kind != "all":
            v["N" + name] = len(selected)
        v[name] = metrics(scores, selected, "luna", cls) + metrics(
            scores, selected, "deepseek", cls
        )
    draws = collections.defaultdict(list)
    for x in scores:
        draws[x["config_id"], x["model"]].append(x["result"])
    five = {}
    for model, prefix in MODELS:
        wins = {i: draws[i, model].count("FULL_MATCH_CHALLENGE") for i in ids}
        five[model] = {i for i, n in wins.items() if n == 5}
        v[prefix + "AllFive"] = len(five[model])
        v[prefix + "Never"] = sum(n == 0 for n in wins.values())
        v[prefix + "Curve"] = " ".join(
            f"({k},{100*sum(math.comb(n,k)/math.comb(5,k) for n in wins.values())/len(wins):.1f})"
            for k in range(1, 6)
        )
    v.update(
        BothAllFive=len(five["luna"] & five["deepseek"]),
        LunaOnlyAllFive=len(five["luna"] - five["deepseek"]),
        DsOnlyAllFive=len(five["deepseek"] - five["luna"]),
    )
    more = more_macros(scores, ids, cls)
    v.update({k: more[k] for k in MORE})
    for j, d in enumerate([*R.DOMAINS, "All"]):
        selected = [i for i in ids if d == "All" or R.domain(i) == d]
        row = (
            [len(selected)]
            + metrics(scores, selected, "luna", cls)[:2]
            + metrics(scores, selected, "deepseek", cls)[:2]
        )
        v.update({f"family_{j}_{k}": x for k, x in enumerate(row, 1)})
    return v
