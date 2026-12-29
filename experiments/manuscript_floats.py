"""Generate manuscript tables from synthesis, runtime, scaling, and LLM records."""

from pathlib import Path
import argparse, collections, contextlib, io, json, re, statistics, sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))
import results as R
import tables as T
import synthesis_results as FT
import llm as L

REC = ROOT / "records"
TEMPLATES = ROOT / "experiments/templates"
LAYOUT = json.loads((TEMPLATES / "layout.json").read_text())
ENV_LABEL = {tuple(e["key"]): e["label"] for e in LAYOUT["environments"]}
REQ_LABEL = dict(
    LAYOUT["requirements"],
    suspension_discipline="both overdue-bill and contract-end restrictions",
)
POP = R.POP
ALL = POP["main"] + POP["extensions"]
GROUPS = list(R.DOMAINS) + ["Extensions"]
RUNS = {"paper": ("paper",), "ablated": ("ablated",)}
BIG = 100_000
DAGGER = r"$^\dagger$"
CLASS_LABEL = {
    "none": "no restriction",
    "one-step": "one-step",
    "beyond": "beyond one step",
    "NC": "---",
    "unenforceable": r"$I\not\subseteq W$",
}
GRID_LLM = {
    "FULL_MATCH_CHALLENGE": "lMatch",
    "SAFE_REFUSAL": "lStrong",
    "UNSAFE_EXPOSURE": "lWeak",
    "NO_PROGRAM": "lFail",
    "NON_TOTAL": "lFail",
    "TRUNCATED_NON_TOTAL": "lFail",
}


def clean_tex(text):
    while r"\rev{" in text:
        start = text.index(r"\rev{")
        pos = start + 5
        depth = 1
        while depth:
            if text[pos] == "{":
                depth += 1
            elif text[pos] == "}":
                depth -= 1
            pos += 1
        text = text[:start] + text[start + 5 : pos - 1] + text[pos:]
    lines = []
    for line in text.splitlines():
        m = re.search(r"(?<!\\)%", line)
        if m:
            line = line[: m.start()]
            if not line.strip():
                continue
            line += "%"
        lines.append(line)
    return "\n".join(lines).strip() + "\n"


def rev(x):
    return r"\rev{" + str(x) + "}"


def fill(template, values, old=None, unmarked=()):
    def sub(m):
        value = values[m[1]]
        return (
            " & ".join(map(str, value)) if isinstance(value, list) else str(value)
        ) + m[2]

    text = re.sub(r"@@([A-Za-z0-9_]+)@@( *)", sub, template)
    assert "@@" not in text
    return text


def template(name, edits=()):
    text = (TEMPLATES / name).read_text()
    for a, b in edits:
        assert text.count(a) == 1, (name, a)
        text = text.replace(a, b)
    return text


def load_runs(runs):
    FT.RUNS = runs
    out = {}
    for name, known in (("paper", True), ("ablated", False)):
        rows, classes = FT.load(*RUNS[name])
        out[name] = (FT.scenario(rows, classes, known=known), rows, classes)
    return out


def phase_s(r, name):
    p = FT.phase(r, name) if r else None
    return (p["end_s"] - p["start_s"]) if p else None


def cost_rows(name, S, rows, classes):

    G = json.loads((REC / "guard_sizes.json").read_text())
    census = json.loads((REC / f"runtime/census_{name}.json").read_text())
    model = json.loads((REC / "model_sizes.json").read_text())
    out = {}
    for i in ALL:
        r, e = rows.get(i), S[i]
        route = e["route"]
        g = (
            next(
                (G[f"{run}|{i}"] for run in reversed(RUNS[name]) if f"{run}|{i}" in G),
                {},
            )
            if route != "NC"
            else {}
        )
        lat = ((classes.get(i) or {}).get("explore") or {}).get(
            "decision_latency"
        ) or {}
        dec, src = lat.get("median_us"), "classification"
        if dec is None and (census.get(i) or {}).get("frozen_median_ms") is not None:
            dec, src = round(1000 * census[i]["frozen_median_ms"], 1), "census"
        bnd, fin = FT.phase(r, "boundedness") if r else None, (
            FT.phase(r, "finite") if r else None
        )
        arena = (
            (r.get("arena") or {}).get("states") if r and route == "finite" else None
        )
        assert route != "finite" or r.get("table_states") in (None, arena), i
        out[i] = {
            "group": "Extensions" if i in POP["extensions"] else e["domain"],
            "route": route,
            "total": (r.get("worker_wall_s") or r.get("wall_s")) if r else None,
            "symbolic": phase_s(r, "symbolic"),
            "finite": (fin["end_s"] - bnd["start_s"]) if (bnd and fin) else None,
            "finite_excl_symbolic": (
                (r["worker_wall_s"] - phase_s(r, "symbolic"))
                if route == "finite"
                else None
            ),
            "states": arena,
            "guards": g.get("guard_total"),
            "kind": g.get("kind"),
            "decision_us": dec,
            "decision_source": src if dec is not None else None,
            "facts": model[i]["facts"],
        }
    return out


def fmt_s(x):
    return "--" if x is None else (f"{x:,.0f}" if x >= 10 else f"{x:.1f}")


def compact(n):
    return "--" if n is None else (f"{n / 1e6:.1f}M" if n >= 1e6 else f"{n:,.0f}")


def us_to_ms(us):
    x = us / 1000
    return f"{x:,.0f}" if x >= 10 else (f"{x:.1f}" if x >= 1 else f"{x:.2f}")


def fms(x):
    return (
        "--"
        if x is None
        else (f"{x:,.0f}" if x >= 100 else (f"{x:.1f}" if x >= 10 else f"{x:.2f}"))
    )


def med_of(xs, f):
    xs = [x for x in xs if x is not None]
    return f"{f(statistics.median(xs))} ({f(max(xs))})" if xs else "--"


def span(xs):
    lo, hi = min(xs), max(xs)
    return f"{lo}" if lo == hi else f"{lo}--{hi}"


def trim(s):

    return s.rstrip("0").rstrip(".") if "." in s else s


def suite_values(S):
    main, ext = POP["main"], POP["extensions"]

    def row(ids):
        return (
            [T.envs(ids), len(ids)]
            + [
                sum(S[i]["route"] == r for i in ids)
                for r in ("symbolic", "finite", "NC")
            ]
            + [
                sum(S[i]["class"] == c for i in ids)
                for c in ("none", "one-step", "beyond")
            ]
        )

    rows = [row([i for i in main if S[i]["domain"] == d]) for d in R.DOMAINS] + [
        row(main)
    ]
    solved = sum(S[i]["route"] != "NC" for i in main)
    rows.append(
        ["", ""]
        + [
            T.pct(sum(S[i]["route"] == r for i in main), len(main)) + r"\%"
            for r in ("symbolic", "finite", "NC")
        ]
        + [
            T.pct(sum(S[i]["class"] == c for i in main), solved) + r"\%"
            for c in ("none", "one-step", "beyond")
        ]
    )
    rows.append(row(ext))
    return {f"suite_{j}_{k}": v for j, r in enumerate(rows) for k, v in enumerate(r, 1)}


def table1_suite(S):
    t = template(
        "table1_suite.tex",
        [
            (
                r"\caption{\texttt{RelShield} synthesis results. The upper block is the main census on the benchmark environments "
                r"with percentages taken over it. The last row reports the controlled extensions separately.}",
                r"\caption{\texttt{RelShield} synthesis results. \rev{The main census and controlled extensions are reported "
                r"separately. One extension has no shield ($I\not\subseteq W$).}}",
            )
        ]
        + [(f"@@suite_6_{k}@@\\%", f"@@suite_6_{k}@@") for k in range(3, 9)],
    )
    assert sum(S[i]["class"] == "unenforceable" for i in POP["extensions"]) == 1
    return "" + fill(t, suite_values(S))


def extension_values(S):
    v = {}
    for j, i in enumerate(LAYOUT["extensions_order"]):
        v[f"extensions_{j}_outcome"] = (
            S[i]["route"] if S[i]["route"] != "NC" else S[i]["nc"]
        )
        v[f"extensions_{j}_class"] = CLASS_LABEL[S[i]["class"]]
    return v


def extensions(S):
    return fill(template("extensions.tex"), extension_values(S))


def state_preserving_ablation(A):
    main, ext = POP["main"], POP["extensions"]
    classes = ("none", "one-step", "beyond", "unenforceable")
    names = {
        "Telecom": r"$\tau^2$-bench Telecom",
        "Airline": r"$\tau^2$-bench Airline",
        "Banking": r"$\tau^2$-bench Banking",
        "AppWorld": "AppWorld",
        "WorkBench": "WorkBench",
    }

    def row(label, ids):
        cells = (
            [label, FT.envs(ids), len(ids)]
            + [
                sum(A[i]["route"] == r for i in ids)
                for r in ("symbolic", "finite", "NC")
            ]
            + [sum(A[i]["class"] == c for i in ids) for c in classes]
        )
        return " & ".join(rev(c) for c in cells) + r" \\"

    solved = sum(A[i]["route"] != "NC" for i in main)
    share = (
        ["Share", "", ""]
        + [
            FT.pct(sum(A[i]["route"] == r for i in main), len(main)) + r"\%"
            for r in ("symbolic", "finite", "NC")
        ]
        + [
            FT.pct(sum(A[i]["class"] == c for i in main), solved) + r"\%"
            for c in classes
        ]
    )
    head = [
        "Benchmark",
        "Env.",
        "Inst.",
        "Symbolic",
        "Finite",
        "NC",
        r"$\Sstar{=}\Gc$",
        r"$\Sstar{=}\Sone$",
        r"$\Sstar{\subsetneq}\Sone$",
        r"$I{\not\subseteq}W$",
    ]
    lines = [
        r"{\small\setlength{\tabcolsep}{3.2pt}",
        r"\begin{longtable}{@{}lrr@{\hspace{7pt}}rrr@{\hspace{7pt}}rrrr@{}}",
        r"\caption{\rev{Synthesis after removing state-preserving calls.",
        r"The main census and controlled extensions are reported separately.",
        f"Synthesis shares use all census instances; outcome shares use the {solved} certified",
        r"instances. $I\not\subseteq W$ denotes certified nonexistence; NC denotes no",
        r"certificate within the budget.}}\label{tab:state-preserving-ablation}\\",
        r"\toprule",
        r" & & & \multicolumn{3}{c}{\rev{\texttt{RelShield}}} & \multicolumn{4}{c}{\rev{Certified outcome}} \\",
        r"\cmidrule(lr){4-6}\cmidrule(l){7-10}",
        " & ".join(rev(h) for h in head) + r" \\",
        r"\midrule",
    ]
    lines += [
        row(names[d], [i for i in main if A[i]["domain"] == d]) for d in R.DOMAINS
    ]
    lines += [
        r"\midrule",
        row("Total", main),
        " & ".join(rev(c) for c in share) + r" \\",
        r"\midrule",
        row("Controlled extensions", ext),
        r"\bottomrule",
        r"\end{longtable}}",
    ]
    return "\n".join(lines) + "\n"


def specification_effort(S):
    E = json.loads((REC / "spec_effort.json").read_text())["environments"]
    M = json.loads((REC / "model_sizes.json").read_text())
    counted = ("schema", "tools", "events", "integrity", "requirement")
    lines = [
        r"{\small\setlength{\tabcolsep}{8pt}",
        r"\begin{longtable}{@{}lrrr@{}}",
        r"\caption{\rev{Specification effort for the benchmark-derived models. Relation and tool",
        r"ranges cover the evaluated configurations. AppWorld includes two apps.}}\label{tab:specification-effort}\\",
        r"\toprule",
        r"\rev{Environment} & \rev{Relations} & \rev{Tools} & \rev{Specification lines} \\",
        r"\midrule",
    ]
    for d in R.DOMAINS:
        ids = [i for i in POP["main"] if S[i]["domain"] == d]
        lines.append(
            " & ".join(
                rev(c)
                for c in (
                    d,
                    span([M[i]["relations"] for i in ids]),
                    span([M[i]["agent_tools"] for i in ids]),
                    f"{sum(E[d].get(c, 0) for c in counted):,}",
                )
            )
            + r" \\"
        )
    lines += [r"\bottomrule", r"\end{longtable}}"]
    return "\n".join(lines) + "\n"


COST_CAPTION = {
    "paper": "Original instances",
    "ablated": "State-preserving calls removed",
}


def costs(name, C):
    head = [
        r"Domain",
        r"\shortstack{Total time\\(s)}",
        r"\shortstack{Finite, excl.\\symbolic (s)}",
        r"\shortstack{Finite\\states}",
        r"\shortstack{Guard size\\(nodes)}",
        r"\shortstack{Check time\\(ms)}",
    ]
    lines = [
        r"{\small\setlength{\tabcolsep}{4pt}",
        r"\begin{longtable}{@{}lrrrrr@{}}",
        r"\caption{\rev{"
        + COST_CAPTION[name]
        + r": median (maximum) over certified instances, using the definitions "
        r"above.}}\label{tab:costs-" + name + r"}\\",
        r"\toprule",
        " & ".join(rev(h) for h in head) + r" \\",
        r"\midrule",
    ]
    for g in GROUPS + [None]:
        cert = [
            c
            for c in C.values()
            if c["route"] != "NC" and (g is None or c["group"] == g)
        ]
        big = [c for c in cert if c["facts"] > BIG]
        cells = [
            g or "All",
            med_of([c["total"] for c in cert], fmt_s),
            med_of([c["finite_excl_symbolic"] for c in cert], lambda x: f"{x:.1f}"),
            med_of([c["states"] for c in cert], compact),
            med_of([c["guards"] for c in cert], compact),
            med_of([c["decision_us"] for c in cert if c["facts"] <= BIG], us_to_ms)
            + (DAGGER if big else ""),
        ]
        if g is None:
            lines.append(r"\midrule")
        lines.append(" & ".join(rev(c) for c in cells) + r" \\")
    lines += [r"\bottomrule", r"\end{longtable}}"]
    return "\n".join(lines) + "\n"


def per_instance(name, S, C):
    head = (
        " & ".join(
            rev(h)
            for h in (
                r"Environment; requirement",
                r"\shortstack{Total\\(s)}",
                r"\shortstack{Symbolic\\(s)}",
                r"\shortstack{Finite\\(s)}",
                r"\shortstack{Finite\\states}",
                r"\shortstack{Guard\\nodes}",
                r"\shortstack{Check\\(ms)}",
            )
        )
        + r" \\"
    )
    caption = (
        f"{COST_CAPTION[name] if name == 'paper' else 'Ablated instances'}: per-instance costs. Phase times are in "
        r"seconds; check times are medians in milliseconds. A dash marks an unavailable or inapplicable value; "
        r"\emph{table} denotes a finite decision table, and NC marks an uncertified instance."
    )
    lines = [
        r"{\footnotesize\setlength{\tabcolsep}{3pt}\renewcommand{\arraystretch}{1.03}",
        r"\begin{longtable}{@{}L{5.4cm}rrrrrr@{}}",
        r"\caption{\rev{"
        + caption
        + r"}}\label{tab:per-instance-costs-"
        + name
        + r"}\\",
        r"\toprule",
        head,
        r"\midrule",
        r"\endfirsthead",
        r"\toprule",
        head,
        r"\midrule",
        r"\endhead",
        r"\midrule",
        r"\multicolumn{7}{r}{\rev{Continued on next page}}\\",
        r"\endfoot",
        r"\bottomrule",
        r"\endlastfoot",
    ]
    small = lambda x: r"$<0.1$" if x is not None and x < 0.05 else fmt_s(x)
    for g in GROUPS:
        ids = sorted(i for i in ALL if C[i]["group"] == g)
        lines.append(r"\multicolumn{7}{@{}l}{\rev{\emph{" + g + r"}}}\\*")
        for i in ids:
            c, cfg = C[i], R.CONFIG[i]
            label = (
                ENV_LABEL[(cfg["plant"], cfg["initial_family"], cfg["menu"])]
                + r"; \newline "
                + REQ_LABEL[cfg["psi_id"]]
                + (" (NC)" if c["route"] == "NC" else "")
            )
            guards = (
                f"{c['guards']:,}"
                if c["guards"] is not None
                else ("table" if c["kind"] == "FiniteTableShield" else "--")
            )
            check = (
                "--"
                if c["decision_us"] is None
                else f"{c['decision_us'] / 1000:,.2f}"
                + (DAGGER if c["decision_source"] == "census" else "")
            )
            cells = [
                label,
                fmt_s(c["total"]),
                small(c["symbolic"]),
                small(c["finite"]),
                "--" if c["states"] is None else str(c["states"]),
                guards,
                check,
            ]
            lines.append(" & ".join(rev(x) for x in cells) + r" \\")
    lines.append(r"\end{longtable}}")
    return "\n".join(lines) + "\n"


def telecom_runtime_scaling():
    data = json.loads((REC / "scaling/scaling_sampled.json").read_text())
    A, B = data["A"], data["B"]
    assert sorted(A["sizes"], key=int) == sorted(B["sizes"], key=int)

    def mm(s):
        return f"{trim(fms(s['median_ms']))} ({trim(fms(s['max_observed_ms']))})"

    lines = [
        r"{\small\setlength{\tabcolsep}{4pt}",
        r"\begin{longtable}{@{}rrrllll@{}}",
        r"\caption{\rev{Telecom runtime scaling with the exact evaluator optimization.",
        r"Times are median (largest observed) in milliseconds. Each arm checks the same",
        r"number of calls at each size. A is the overdue-plus-payment variant; B is the",
        r"overdue-only variant.}}\label{tab:telecom-runtime-scaling}\\",
        r"\toprule",
        r" & & & \multicolumn{2}{c}{\rev{Variant A}} & \multicolumn{2}{c}{\rev{Variant B}} \\",
        r"\cmidrule(lr){4-5}\cmidrule(l){6-7}",
        r"\rev{Customers} & \rev{Facts} & \rev{Checks} & \rev{Permitted} & \rev{Blocked} & \rev{Permitted} & \rev{Blocked} \\",
        r"\midrule",
    ]
    for k in sorted(A["sizes"], key=int):
        a, b = A["sizes"][k], B["sizes"][k]
        ea, eb = a["enforcement"], b["enforcement"]
        assert (
            ea["calls_checked"] == eb["calls_checked"]
            and a["size"]["facts"] == b["size"]["facts"]
        )
        assert ea.get("complete", True) and eb.get("complete", True)
        cells = [
            k,
            f"{a['size']['facts']:,}",
            f"{ea['calls_checked']:,}",
            mm(ea["planned"]["permitted"]),
            mm(ea["planned"]["blocked"]),
            mm(eb["planned"]["permitted"]),
            mm(eb["planned"]["blocked"]),
        ]
        lines.append(" & ".join(rev(c) for c in cells) + r" \\")
    lines += [r"\bottomrule", r"\end{longtable}}"]
    return "\n".join(lines) + "\n"


DISPUTE = (
    ("dcb084/C3_bounded_uncontrollable", "C3, bounded environment"),
    ("banking/dispute_discipline", "Day per call"),
    ("banking/turn_taking", "Turn-taking day"),
)


def dispute_obligation_scaling():
    head = (
        r"\rev{Accounts} & \rev{Obligations} & \rev{\shortstack{Finite\\states}} & \rev{\shortstack{Finite\\time (s)}} & "
        r"\rev{\shortstack{States under\\shield}} & \rev{\shortstack{Checks\\timed}} & \rev{\shortstack{Check time\\(ms)}} \\"
    )
    lines = [
        r"{\small\setlength{\tabcolsep}{5pt}\begin{longtable}{@{}rrrrrrr@{}}",
        r"\caption{\rev{Scaling the three dispute extensions with accounts and outstanding",
        r"filing obligations. Finite time covers the finite procedure alone. Finite states",
        r"belong to the synthesized game, and states under shield to the timed exploration.",
        r"Check times are in milliseconds, as median (maximum).}}\label{tab:dispute-obligation-scaling}\\",
        r"\toprule",
        head,
        r"\midrule",
    ]
    for n, (cid, title) in enumerate(DISPUTE):
        d = json.loads(
            (
                REC / "scaling/dispute_obligation" / (cid.replace("/", "__") + ".json")
            ).read_text()
        )
        if n:
            lines.append(r"\midrule")
        lines.append(r"\multicolumn{7}{@{}l}{\rev{\emph{" + title + r"}}}\\*")
        for r in d["rows"]:
            if r["certified"]:
                e = r["explore"]
                lat = e["decision_latency"]
                cells = [
                    r["k"],
                    r["obligations"],
                    f"{r['arena_states']:,}",
                    f"{r['synth_s']:.1f}",
                    f"{e['n_states']:,}",
                    f"{lat['n']:,}",
                    f"{lat['median_us'] / 1000:.2f} ({lat['max_us'] / 1000:.2f})",
                ]
                lines.append(" & ".join(rev(c) for c in cells) + r" \\")
            else:
                assert str(r.get("finite_stop")).startswith("arena exceeded 20000"), r
                lines.append(
                    f"{rev(r['k'])} & {rev(r['obligations'])} & "
                    + r"\multicolumn{5}{l}{"
                    + rev(
                        f"State limit reached after {r['synth_s']:.0f}\\,s; no certificate"
                    )
                    + r"}\\"
                )
    lines += [r"\bottomrule", r"\end{longtable}}"]
    return "\n".join(lines) + "\n"


LLM_NUMBERS = r"""% Final LLM panel: 40 certified census instances, five trials per model.


\newcommand{\NReliability}{@@NReliability@@}
\newcommand{\NKindNone}{@@NKindNone@@}
\newcommand{\NKindOne}{@@NKindOne@@}

\newcommand{\LunaPassOne}{@@LunaPassOne@@}
\newcommand{\DsPassOne}{@@DsPassOne@@}
\newcommand{\LunaPassFive}{@@LunaPassFive@@}
\newcommand{\DsPassFive}{@@DsPassFive@@}

\newcommand{\LunaAllFive}{@@LunaAllFive@@}
\newcommand{\DsAllFive}{@@DsAllFive@@}
\newcommand{\BothAllFive}{@@BothAllFive@@}
\newcommand{\LunaOnlyAllFive}{@@LunaOnlyAllFive@@}
\newcommand{\DsOnlyAllFive}{@@DsOnlyAllFive@@}
\newcommand{\NeitherAllFive}{@@NeitherAllFive@@}
\newcommand{\LunaNever}{@@LunaNever@@}
\newcommand{\DsNever}{@@DsNever@@}
\newcommand{\EitherEver}{@@EitherEver@@}

\newcommand{\LunaRefN}{@@LunaRefN@@}
\newcommand{\LunaRefGc}{@@LunaRefGc@@}
\newcommand{\DsRefN}{@@DsRefN@@}
\newcommand{\DsRefGc}{@@DsRefGc@@}

\newcommand{\LunaOver}{@@LunaOver@@}
\newcommand{\DsOver}{@@DsOver@@}

\newcommand{\LunaCurve}{@@LunaCurve@@}
\newcommand{\DsCurve}{@@DsCurve@@}


\newcommand{\KindNone}{@@KindNone@@}
\newcommand{\KindOne}{@@KindOne@@}
\newcommand{\KindAll}{@@KindAll@@}
\newcommand{\NExtOne}{@@NExtOne@@}
\newcommand{\NExtVia}{@@NExtVia@@}
\newcommand{\ExtOne}{@@ExtOne@@}
\newcommand{\ExtVia}{@@ExtVia@@}
"""


def llm_floats(values):
    return {
        "llm_numbers.tex": fill(LLM_NUMBERS, values),
        "appx_results.tex": fill(template("appx_results.tex"), values),
        "table2_llm.tex": template("table2_llm.tex"),
    }


def grids(S, scores):

    draws = collections.defaultdict(list)
    for r in scores:
        if r["study"] == "reliability":
            draws[(r["config_id"], r["model"])].append(r["result"])
    values = {}
    for name, c in LAYOUT["grid_slots"].items():
        i, kind, p0, p1 = c["id"], c["kind"], c["p0"], c["p1"]
        route = S[i]["route"]
        color = {"symbolic": "cGlob", "finite": "cFin"}.get(
            route, "cDecl" if S[i]["nc"] == "no cert." else "cBud"
        )
        if kind != "Outcome" and route == "NC":
            values[name] = (
                rf"\draw[{color},line width=0.5pt] ({p0}) rectangle ({p1}) ({p0}) -- ({p1});"
            )
            continue
        if kind == "Kind":
            color = {"none": "kGc", "one-step": "kS1", "beyond": "kSub"}[S[i]["class"]]
        elif kind in ("Luna", "Ds"):
            outcomes = set(draws[(i, "luna" if kind == "Luna" else "deepseek")])
            assert outcomes, (i, kind)
            color = "lAmb" if len(outcomes) > 1 else GRID_LLM[next(iter(outcomes))]
        values[name] = rf"\fill[{color}] ({p0}) rectangle ({p1});"
    return (
        ""
        "% Original geometry and semantic colors are retained; changed figure captions use \\rev.\n"
        + fill(template("appx_grids.tex"), values)
    )


def generate(out, scores=None, evidence=None):
    global REC
    REC = Path(evidence) if evidence else ROOT / "records"
    target = Path(out) / "floats"
    target.mkdir(parents=True, exist_ok=True)
    D = load_runs(REC / "runs")
    (B, brows, bcls), (A, arows, acls) = D["paper"], D["ablated"]
    scores_data = json.loads(
        Path(scores or ROOT / "records/llm_scores.json").read_text()
    )
    llm_values = L.values(scores_data)
    files = {
        "table1_suite.tex": table1_suite(B),
        "appx_extensions.tex": extensions(B),
        "appx_grids.tex": grids(B, scores_data),
        **llm_floats(llm_values),
        "appx_state_preserving_ablation.tex": state_preserving_ablation(A),
        "appx_specification_effort.tex": specification_effort(B),
        "appx_telecom_runtime_scaling.tex": telecom_runtime_scaling(),
        "appx_dispute_obligation_scaling.tex": dispute_obligation_scaling(),
    }
    for name, (S, rows, classes) in D.items():
        C = cost_rows(name, S, rows, classes)
        files[f"appx_costs_{name}.tex"] = costs(name, C)
        files[f"appx_per_instance_costs_{name}.tex"] = per_instance(name, S, C)
    for name, text in sorted(files.items()):
        (target / name).write_text(clean_tex(text))
    return target


def main():
    p = argparse.ArgumentParser(description="Generate the manuscript tables.")
    p.add_argument("--out", type=Path, default=ROOT / "output/paper")
    p.add_argument("--evidence", type=Path)
    p.add_argument("--scores", type=Path)
    a = p.parse_args()
    print("Generated tables:", generate(a.out, a.scores, a.evidence))


if __name__ == "__main__":
    main()
