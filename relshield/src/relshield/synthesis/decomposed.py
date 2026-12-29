"""Implement decomposed for RelShield."""


from __future__ import annotations

import time
import os
from typing import Callable, Dict, List, Optional, Sequence, Tuple

from ..logic.formula import Formula, Not, conj, relations_of
from ..logic.simplify import alpha_key, simplify
from ..spec.domain import Assign, Problem, ToolSpec
from . import smt
from .wp import all_calls_keep, no_controllable_call_enabled, some_call_keeps


def writes_of(schema, tool: ToolSpec) -> frozenset:
    out = set()
    for b in tool.branches:
        for rel, asg in b.resolved_assign(schema).items():
            if asg != Assign.frame(rel, len(schema.relations[rel])):
                out.add(rel)
        if b.fresh or b.choose:
            out.add("__fresh_or_choice__")
    return frozenset(out)


class DecomposedK1:


    def __init__(
        self,
        problem: Problem,
        ics: Sequence[Formula],
        timeout_ms: int,
        base_case: Callable[[], Tuple[int, int, List[str]]],
        max_candidates: int = 6,
        wall_s: float = 900.0,
        outer_deadline: Optional[float] = None,
    ) -> None:
        self.problem = problem
        self.ics = tuple(ics)
        self.timeout_ms = timeout_ms
        self.base_case = base_case
        self.max_candidates = max_candidates
        self.wall_s = wall_s
        self.outer_deadline = outer_deadline
        self.psi_key = alpha_key(simplify(problem.policy.psi))
        self.record: Dict[str, object] = {"applied": False}
        self.skip_plain = False
        self.optimized = os.environ.get("RELSHIELD_DECOMPOSED_PROOFS", "1") == "1"
        self._proof_psi = None
        self._formula_cache = {}
        self.query_trace = []

    def _order(self, a: ToolSpec) -> List[ToolSpec]:
        dom = self.problem.domain
        psi_rels = set(relations_of(self.problem.policy.psi))
        others = [b for b in dom.controllable_tools if b is not a]
        frame = [b for b in others if not (writes_of(dom.schema, b) & psi_rels)]
        rest = [b for b in others if b not in frame]


        ordered = [a] + frame + rest
        return ordered if self.optimized else ordered[: self.max_candidates]

    def _formula(self, kind, tool):
        key = kind, tool.name
        if key not in self._formula_cache:
            dom, psi = self.problem.domain, self._proof_psi
            if kind == "enabled":
                f = Not(no_controllable_call_enabled(dom, tools=[tool]))
            elif kind == "safe":
                f = some_call_keeps(dom, psi, tools=[tool], identity_fast_path=True)
            else:
                f = all_calls_keep(dom, psi, tools=[tool], identity_fast_path=True)
            from .normalize import Budget, normalize_guard
            from types import SimpleNamespace
            from ..logic.formula import Top
            f = normalize_guard(dom, SimpleNamespace(params=(), guard=Top()), f,
                                Budget(use_solver=False, max_ab_iters=1, max_log=0)).final
            self._formula_cache[key] = f
        return self._formula_cache[key]

    def _query(self, lhs, rhs, deadline, certifying):
        from .fixpoint import SymbolicBudgetExceeded

        if time.monotonic() > deadline:
            raise SymbolicBudgetExceeded()
        if self.optimized:
            remaining = max(1, int(1000 * (deadline - time.monotonic())))


            cap = min(remaining, 600000) if certifying else min(remaining, 1500)
            started = time.monotonic()
            r = smt.implies_valid(self.problem.domain.schema, lhs, rhs, self.timeout_ms,
                                  certifying=certifying, preprocess=True, wall_ms=cap)
            self.query_trace.append({"status":r.status, "reason":r.reason_unknown,
                                     "certifying":certifying, "seconds":round(time.monotonic()-started,4)})
            if os.environ.get("RELSHIELD_TRACE_ITERATION") == "1":
                import json
                print(json.dumps({"event":"decomposed_query", **self.query_trace[-1]}), flush=True)
            return r
        if certifying:

            return smt.implies_valid(self.problem.domain.schema, lhs, rhs, self.timeout_ms, certifying=True)
        return smt.implies_valid(self.problem.domain.schema, lhs, rhs, self.timeout_ms)

    def _attempt(self, assume: Tuple[Formula, ...], deadline: float):


        from .fixpoint import SymbolicBudgetExceeded

        dom, psi = self.problem.domain, self.problem.policy.psi
        if self.optimized:
            if self._proof_psi is None:
                from .proof_opt import reduce_adom
                from ..logic.formula import size
                self._proof_psi, reduction = reduce_adom(dom, psi, min(self.timeout_ms, 1000))
                self.record["policy_reduction"] = {"status":reduction, "before":size(psi), "after":size(self._proof_psi)}
            psi = self._proof_psi
        base = conj(psi, *assume)
        n_queries = 0
        witnesses: Dict[str, str] = {}
        try:
            for u in dom.uncontrollable_tools:
                rhs = self._formula("all", u) if self.optimized else all_calls_keep(dom, psi, tools=[u])
                r = self._query(base, rhs, deadline, False)
                n_queries += 1
                if r.status == "UNKNOWN":
                    r = self._query(base, rhs, deadline, True)
                    n_queries += 1
                if not r.proved:


                    return False, n_queries, witnesses, f"uncontrollable {u.name}: {r.status}"
            pending = []
            for a in dom.controllable_tools:
                if self.optimized:


                    r = self._query(base, self._formula("all", a), deadline, False)
                    n_queries += 1
                    if r.proved:
                        witnesses[a.name] = a.name
                        continue
                enabled_a = self._formula("enabled", a) if self.optimized else Not(no_controllable_call_enabled(dom, tools=[a]))
                found = None
                uncertain = []
                for b in self._order(a):
                    rhs = self._formula("safe", b) if self.optimized else some_call_keeps(dom, psi, tools=[b])
                    r = self._query(conj(base, enabled_a), rhs, deadline, False)
                    n_queries += 1
                    if r.proved:
                        found = b.name
                        break
                    if r.status != "COUNTEREXAMPLE":
                        uncertain.append(b)
                if found is None:
                    pending.append((a, enabled_a, uncertain))
                else:
                    witnesses[a.name] = found
            for a, enabled_a, uncertain in pending:
                found = None
                for b in (uncertain if self.optimized else self._order(a)):
                    rhs = self._formula("safe", b) if self.optimized else some_call_keeps(dom, psi, tools=[b])
                    r = self._query(conj(base, enabled_a), rhs, deadline, True)
                    n_queries += 1
                    if r.proved:
                        found = b.name
                        break
                if found is None:
                    return False, n_queries, witnesses, f"no witness tool found for {a.name}"
                witnesses[a.name] = found
        except SymbolicBudgetExceeded:
            return False, n_queries, witnesses, "wall budget of the decomposed check exhausted"
        return True, n_queries, witnesses, ""

    def __call__(self, x: Formula, y: Formula) -> Tuple[bool, str, str]:
        if alpha_key(x) != self.psi_key:
            return (False, "NONE", "decomposed check applies only to the first comparison")
        t0 = time.monotonic()
        deadline = t0 + self.wall_s
        if self.outer_deadline is not None:
            deadline = min(deadline, self.outer_deadline)
        self.record = {"applied": True}
        self.query_trace = []
        if self.optimized:
            self.record["query_trace"] = self.query_trace
        if self.skip_plain:
            ok, n, wit, why = False, 0, {}, "plain comparison already refuted"
            self.record.update(plain_ok=False, plain_queries=0, plain_why=why, skipped_plain=True)
            refuted = False
        else:


            plain_deadline = deadline
            if self.optimized and self.ics:
                plain_deadline = min(deadline, t0 + min(30.0, self.wall_s / 4))
            ok, n, wit, why = self._attempt((), plain_deadline)
            self.record.update(plain_ok=ok, plain_queries=n, plain_why=why)
            refuted = why.startswith("uncontrollable ") and why.endswith(": COUNTEREXAMPLE")
        if ok:
            self.record.update(assume_ics=False, witnesses=wit, seconds=round(time.monotonic() - t0, 3))
            return (True, "L1", f"decomposed k=1 proof (FIX 2): {n} queries, no assumptions")
        if self.ics:
            ok, n2, wit, why2 = self._attempt(self.ics, deadline)
            self.record.update(ic_ok=ok, ic_queries=n2, ic_why=why2)
            if ok:
                good, tot, notes = self.base_case()
                self.record.update(base_case=[good, tot], base_case_notes=notes[:5])
                if tot and good == tot:
                    self.record.update(assume_ics=True, witnesses=wit, seconds=round(time.monotonic() - t0, 3))
                    return (
                        True,
                        "L1",
                        f"decomposed k=1 proof (FIX 2): {n + n2} queries, relativised to "
                        f"{len(self.ics)} inductive integrity constraint(s); base case holds on {good}/{tot} pairs",
                    )
                why = f"integrity base case fails on {tot - good}/{tot} (initial state, constraint) pairs"
        self.record.update(seconds=round(time.monotonic() - t0, 3))
        refuted = refuted or (why.startswith("uncontrollable ") and why.endswith(": COUNTEREXAMPLE"))
        if refuted:

            return (False, "NONE", f"COUNTEREXAMPLE: decomposed check, {why}")
        return (False, "NONE", f"decomposed k=1 proof failed: {why}")
