"""Read certified synthesis outcomes and procedure-specific measurements."""

from pathlib import Path
import json
from decimal import Decimal, ROUND_HALF_UP
import results as R

ROOT = R.ROOT
RUNS = ROOT / "records/runs"
POP, CONFIG, DOMAINS = R.POP, R.CONFIG, R.DOMAINS
ALL = POP["main"] + POP["extensions"]
SUB_DOMAIN = R.DOMAIN
FIN_BUDGET = 1800.0
SYM_BUDGET = 1800.0


def load(*names):

    rows, classes = {}, {}
    for n in names:
        d = RUNS / n
        if not (d / "synthesis.json").exists():
            continue
        if (d / "classes.json").exists():
            classes.update(json.loads((d / "classes.json").read_text()))
        for r in json.loads((d / "synthesis.json").read_text()):
            rows[r["id"]] = r
    return rows, classes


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


def phase(r, name):
    for p in r.get("phase_log") or []:
        if p["phase"] == name:
            return p
    return None


def route_of(r):
    if r is None:
        return "missing"
    if r.get("exact_interface_certified"):
        return "symbolic" if r.get("synthesis_route") == "GLOBAL_SYMBOLIC" else "finite"
    return "NC"


def nc_kind(r):
    if r.get("status") == "FAILURE":
        return "resource failure"
    return "budget" if r.get("status") == "TIMEOUT" else "no cert."


def entry(r, cls):

    rt = route_of(r)
    e = {
        "route": rt if rt != "missing" else "NC",
        "domain": SUB_DOMAIN.get(r["id"]) if r else None,
        "report": r,
    }
    if rt in ("symbolic", "finite"):
        e["class"] = cls.get(r["id"], {}).get("class", "unverified")
        e["nc"] = None
    else:
        e["class"] = "NC"
        e["nc"] = nc_kind(r) if r else "missing"
    return e


def ablations(base_rows, fo_rows):

    out = {}
    for i in ALL:
        b = base_rows.get(i)
        res = {}
        if b is None:
            out[i] = {"sym": ("missing", None), "fin": ("missing", None)}
            continue
        sym_p = phase(b, "symbolic")
        sym_t = (sym_p["end_s"] - sym_p["start_s"]) if sym_p else None
        if route_of(b) == "symbolic":
            res["sym"] = ("solved", b.get("worker_wall_s"))
            fo = fo_rows.get(i)
            if fo is None:
                res["fin"] = ("not run", None)
            elif route_of(fo) == "finite":
                res["fin"] = ("solved", fo.get("worker_wall_s"))
            else:
                res["fin"] = (
                    "failed: " + fail_reason(fo),
                    fo.get("worker_wall_s") or fo.get("wall_s"),
                )
        else:
            prog = b.get("progress") or {}
            sym_done = next(
                (p for p in prog.get("done") or [] if p["phase"] == "symbolic"), None
            )
            if sym_t is None and sym_done:
                sym_t = sym_done["end_s"] - sym_done["start_s"]
            stop = b.get("symbolic_stop") or (
                "time budget"
                if (sym_done and sym_t >= SYM_BUDGET)
                else prog.get("current")
            )
            res["sym"] = (f"failed: {stop or 'killed'}", sym_t)
            bp, fp = phase(b, "boundedness"), phase(b, "finite")
            fin_t = (fp["end_s"] - bp["start_s"]) if (bp and fp) else None
            static = phase(b, "static")
            static_t = (static["end_s"] - static["start_s"]) if static else 0.0
            if route_of(b) == "finite":
                if fin_t is not None and fin_t <= FIN_BUDGET:
                    res["fin"] = ("solved", round(static_t + fin_t, 1))
                else:
                    res["fin"] = ("failed: needs > 30 min", fin_t)
            elif b.get("status") == "TIMEOUT":
                cur = str(prog.get("current", ""))
                if cur in ("boundedness", "finite", "after boundedness"):
                    had = (3600 - sym_done["end_s"]) if sym_done else None
                    res["fin"] = (
                        (
                            "failed: needs > 30 min"
                            if (had is not None and had > FIN_BUDGET)
                            else "failed: wall clock"
                        ),
                        round(had, 1) if had is not None else None,
                    )
                else:
                    res["fin"] = ("not reached (wall clock in symbolic phase)", None)
            else:
                res["fin"] = ("failed: " + fail_reason(b), fin_t)
        out[i] = res
    return out


def fail_reason(r):
    if r.get("status") == "TIMEOUT":
        return "wall clock"
    why = (r.get("finite_stop") or "").lower()
    if "boundedness" in why:
        return "no boundedness certificate"
    if "exceeded" in why and "states" in why:
        return "game too large"
    if r.get("status") == "FAILURE":
        return "resource failure"
    return "no certificate"


def scenario(rows, classes, known=False):
    return {i: entry(rows[i], classes) for i in ALL}


def scenarios():
    base, bc = load("paper")
    abl, ac = load("ablated")
    fp, _ = load("finite_paper")
    fa, _ = load("finite_ablated")
    return (
        scenario(base, bc),
        scenario(abl, ac),
        ablations(base, fp),
        ablations(abl, fa),
    )
