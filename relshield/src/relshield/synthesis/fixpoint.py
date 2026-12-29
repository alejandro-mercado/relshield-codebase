"""Construct and certify symbolic winning-region iterates."""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import Callable, Dict, List, Optional, Sequence, Tuple
from ..logic.formula import Formula, Top, conj, size
from ..logic.simplify import alpha_key, simplify
from ..spec.domain import Domain, Policy, Problem
from . import smt
from .wp import F
import os


@dataclass
class Iterate:
    k: int
    formula: Formula
    size: int


@dataclass
class FixpointResult:
    iterates: List[Iterate]
    certified: bool
    level: str
    horizon: Optional[int]
    detail: str = ""


    paused_at: Optional[int] = None
    k1_refuted: bool = False

    rounds: List[dict] = field(default_factory=list)
    stop: str = ""

    @property
    def W(self) -> Optional[Formula]:
        if not self.certified or self.horizon is None:
            return None
        return self.iterates[self.horizon].formula


PROGRESS_HOOK = None


SymbolicBudgetExceeded = smt.BudgetExceeded


Certifier = Callable[[Formula, Formula], Tuple[bool, str, str]]


def syntactic_certifier(x: Formula, y: Formula) -> Tuple[bool, str, str]:
    ok = alpha_key(x) == alpha_key(y)
    return (
        ok,
        "L0",
        "alpha-equivalent iterates" if ok else "iterates differ syntactically",
    )


def smt_certifier(schema, timeout_ms: int = 20000, certifying: bool = True) -> Certifier:


    def go(x: Formula, y: Formula) -> Tuple[bool, str, str]:
        checker = (smt.implies_conjunction_valid if os.environ.get("RELSHIELD_SPLIT_CERTIFY", "1") == "1"
                   else smt.implies_valid)
        r = checker(schema, x, y, timeout_ms, certifying=certifying)

        return (r.proved, "L1", f"{r.status}: {r.detail}")

    return go


def bounded_certifier(instances: Sequence, domain: Domain) -> Certifier:
    from ..logic.evaluate import EvalDomain, holds
    from ..logic.formula import And
    from .wp import eval_domain_for_wp

    def go(x: Formula, y: Formula) -> Tuple[bool, str, str]:
        if not instances:
            return (
                False,
                "NONE",
                "no bounded instances: refusing a vacuous certificate (an empty population certifies every pair of formulas, including Top against Bot)",
            )
        both = And((x, y))
        for d in instances:
            dom = eval_domain_for_wp(domain, d, (), both)
            if holds(d, x, {}, dom) != holds(d, y, {}, dom):
                return (False, "L2", f"iterates differ at {d}")
        return (True, "L2", f"iterates agree on {len(instances)} bounded instances")

    return go


def iterate_fixpoint(
    problem: Problem,
    certifiers: Sequence[Certifier],
    max_iters: int = 8,
    max_size: int = 2000000,
    *,
    start_at_psi: bool = True,
    pause_on_k1_refutation: bool = False,
    resume: Optional[FixpointResult] = None,
    deadline: Optional[float] = None,
) -> FixpointResult:


    import time as _time

    optimized = os.environ.get("RELSHIELD_OPTIMIZE_ITERATION", "1") == "1"
    covered = None
    dom, psi = (problem.domain, problem.policy.psi)
    named = [(c if isinstance(c, tuple) else (getattr(c, "__name__", "certifier"), c)) for c in certifiers]
    if resume is not None:
        xs: List[Iterate] = list(resume.iterates)
        cur: Formula = xs[-1].formula
        k0 = len(xs)
        k1_refuted = resume.k1_refuted
        rounds = list(resume.rounds)
    else:
        xs = [Iterate(0, Top(), 1)]
        cur = Top()
        k0 = 1
        k1_refuted = False
        rounds = []

    def result(certified, level, horizon, detail, stop, **kw):
        return FixpointResult(xs, certified, level, horizon, detail, k1_refuted=k1_refuted,
                              rounds=rounds, stop=stop, **kw)

    def past_deadline():
        return deadline is not None and _time.monotonic() > deadline

    try:
        for k in range(k0, max_iters + 1):
            if past_deadline():
                return result(False, "NONE", None, "symbolic phase reached its time budget", "time budget")
            t0 = _time.monotonic()


            if (k == 3 and k1_refuted and optimized
                    and os.environ.get("RELSHIELD_OPTIMIZE_COVERED_PREDECESSOR", "1") == "1"):
                from .wp import identity_branches_of
                if not identity_branches_of(dom):
                    from .predecessor_opt import CoveredPredecessor
                    from .iteration_opt import normalize_iterate
                    trial = CoveredPredecessor(problem)
                    compact = trial.simplify_step(xs[1].formula)
                    if compact is not None:
                        compact = normalize_iterate(dom, compact)
                        if size(compact) < size(cur):
                            rounds[-1]["original_size"] = size(cur)
                            rounds[-1]["size"] = size(compact)
                            rounds[-1]["predecessor_optimization"] = trial.records[-1]
                            cur = compact
                            xs[-1] = Iterate(k - 1, compact, size(compact))
                            covered = trial
            shortcut = covered.simplify_step(cur) if covered is not None else None
            if k == 1 and start_at_psi:
                nxt = simplify(psi)
            elif shortcut is not None:
                nxt = shortcut
            else:
                nxt = simplify(F(dom, psi, cur, identity_fast_path=optimized))
            raw = size(nxt)
            t_built = _time.monotonic()
            if optimized and k >= 2:


                from .iteration_opt import normalize_iterate

                nxt = normalize_iterate(dom, simplify(conj(cur, nxt)))
            n = size(nxt)
            rec = {"k": k, "size": n, "raw_size": raw, "build_s": round(t_built - t0, 3),
                   "normalize_s": round(_time.monotonic() - t_built, 3)}
            if covered is not None:
                rec["predecessor_optimization"] = covered.records[-1]
            rounds.append(rec)
            xs.append(Iterate(k, nxt, n))
            if PROGRESS_HOOK is not None:
                PROGRESS_HOOK(rounds)
            if n > max_size:
                rec["result"] = "over size budget (not certified)"
                return result(False, "NONE", None, f"iterate {k} exceeded size budget", "size budget")
            if k >= 2:
                refuted = False
                t1 = _time.monotonic()
                attempts = []
                rec["attempts"] = attempts
                for cname, cert in named:
                    if refuted:


                        if not hasattr(cert, "skip_plain"):
                            continue
                        cert.skip_plain = True
                    if past_deadline():
                        rec["cert_s"] = round(_time.monotonic() - t1, 3)
                        rec["result"] = "time budget"
                        return result(False, "NONE", None, "symbolic phase reached its time budget", "time budget")
                    t_c = _time.monotonic()
                    ok, level, detail = cert(cur, nxt)
                    attempts.append({"certifier": cname, "ok": ok, "s": round(_time.monotonic() - t_c, 3),
                                     "detail": str(detail)[:160]})
                    if ok:
                        if covered is not None and level == "L0":
                            level = "L1"
                            detail += "; predecessor simplification certified by SMT"
                        rec["cert_s"] = round(_time.monotonic() - t1, 3)
                        rec["result"] = f"certified ({level})"
                        rec["certified_by"] = cname
                        xs[k - 1] = Iterate(
                            k - 1, simplify(conj(psi, cur)), size(simplify(conj(psi, cur)))
                        )
                        return result(True, level, k - 1, detail, f"certified at k*={k - 1} by {cname}")
                    if k == 2 and str(detail).startswith("COUNTEREXAMPLE"):
                        refuted = True
                rec["cert_s"] = round(_time.monotonic() - t1, 3)
                rec["result"] = "refuted" if refuted else "not proved"
                if PROGRESS_HOOK is not None:
                    PROGRESS_HOOK(rounds)
                if refuted:
                    k1_refuted = True
                    if pause_on_k1_refutation:
                        return result(False, "NONE", None,
                                      "first comparison refuted (W != Q); paused for the finite procedure",
                                      "paused", paused_at=k)
            cur = nxt
    except SymbolicBudgetExceeded:
        if rounds:
            rounds[-1]["result"] = "time budget (interrupted)"
        return result(False, "NONE", None, "symbolic phase reached its time budget", "time budget")
    return result(False, "NONE", None, f"no certified stabilisation within {max_iters} iterations", "round budget")


def default_certifiers(problem: Problem, timeout_ms: int = 20000) -> List[Certifier]:
    return [syntactic_certifier, smt_certifier(problem.domain.schema, timeout_ms)]
