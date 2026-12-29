"""Check whether immediate safety tests realize the certified shield."""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import Dict, List, Mapping, Optional, Sequence, Tuple
from ..logic.evaluate import EvalDomain, holds
from ..logic.formula import And, Formula, Top, implies
from ..logic.instance import Instance
from ..semantics.concrete import Call, FreshSupply, Semantics
from ..spec.domain import Problem

PROVED = "PROVED"
REFUTED = "REFUTED"
UNKNOWN = "UNKNOWN"
GLOBAL = "GLOBAL"
CERTIFIED_FINITE = "CERTIFIED_FINITE"
NO_SCOPE = "NONE"


@dataclass(frozen=True)
class Separator:
    state: Instance
    call: Call
    at_winning_state: bool
    detail: str = ""

    def line(self) -> str:
        where = "WINNING" if self.at_winning_state else "losing"
        return f"{self.call} at a {where} state: one-step safe, not viable"


@dataclass(frozen=True)
class OneStepVerdict:
    on_winning: str
    on_scope: str
    scope: str
    method: str = ""
    detail: str = ""
    n_separating_decisions: Optional[int] = None
    n_separating_decisions_in_scope: Optional[int] = None
    n_states_scored: Optional[int] = None
    n_winning_states_scored: Optional[int] = None
    n_decisions_scored: Optional[int] = None
    separators: Tuple[Separator, ...] = ()
    per_tool: Mapping[str, str] = field(default_factory=dict)
    w_eq_q_on_scope: str = UNKNOWN
    unvalidated_countermodel: bool = False

    @property
    def coincide(self) -> bool:
        return self.w_eq_q_on_scope == PROVED

    @property
    def licenses_lowering(self) -> bool:
        return self.on_scope == PROVED

    def line(self) -> str:
        head = f"one_step_equiv_on_winning={self.on_winning} one_step_equiv_on_scope={self.on_scope} scope={self.scope}"
        if self.coincide:
            head += " (W=Q on this scope, so the two coincide)"
        if self.n_separating_decisions is not None:
            head += f" |Delta(E)|={self.n_separating_decisions}"
            if self.n_separating_decisions_in_scope != self.n_separating_decisions:
                head += f" (in scope, incl. losing states: {self.n_separating_decisions_in_scope})"
        return head + (f"; {self.detail}" if self.detail else "")


def _menus(
    sem: Semantics, inst: Instance, W: Formula, psi: Formula
) -> Tuple[List[Call], List[Call], bool]:
    from .wp import eval_domain_for_wp

    both = And((W, psi))
    dom_here = eval_domain_for_wp(sem.domain, inst, (), both)
    winning = holds(inst, W, {}, dom_here)
    s1: List[Call] = []
    star: List[Call] = []
    for a in sem.enabled(inst):
        if not sem.domain.tool(a.tool).controllable:
            continue
        succ = list(sem.successors(inst, a))
        ok_q = all(
            (
                holds(s, psi, {}, eval_domain_for_wp(sem.domain, s, (), both))
                for s in succ
            )
        )
        ok_w = all(
            (holds(s, W, {}, eval_domain_for_wp(sem.domain, s, (), both)) for s in succ)
        )
        if ok_q:
            s1.append(a)
        if ok_w:
            star.append(a)
    return (s1, star, winning)


def score_population(
    problem: Problem,
    W: Formula,
    psi: Formula,
    population: Sequence[Instance],
    fresh_pool: Optional[Mapping[str, Sequence[object]]] = None,
) -> Tuple[List[Separator], Dict[str, int]]:
    sem = Semantics(problem.domain, FreshSupply(fresh_pool, problem.rigid_set()))
    seps: List[Separator] = []
    counts = {
        "states": 0,
        "winning_states": 0,
        "decisions": 0,
        "sep_in_scope": 0,
        "sep_on_winning": 0,
    }
    for d in population:
        s1, star, winning = _menus(sem, d, W, psi)
        counts["states"] += 1
        counts["winning_states"] += int(winning)
        counts["decisions"] += len(s1) + len([a for a in star if a not in s1])
        starset = {(c.tool, c.args) for c in star}
        for a in s1:
            if (a.tool, a.args) in starset:
                continue
            counts["sep_in_scope"] += 1
            counts["sep_on_winning"] += int(winning)
            seps.append(
                Separator(d, a, winning, "tau(D,a) subseteq Q but not subseteq W")
            )
    return (seps, counts)


def _closed(problem: Problem, tool, body: Formula) -> Formula:
    from .wp import forall_active

    f = body
    for p, s in reversed(tool.params):
        f = forall_active(problem.domain.schema, p, s, f)
    return f


def check_global(
    problem: Problem,
    W_proof: Formula,
    psi: Formula,
    population: Sequence[Instance] = (),
    fresh_pool: Optional[Mapping[str, Sequence[object]]] = None,
    smt_timeout_ms: int = 30000,
    budget: Optional[object] = None,
    w_eq_q: str = UNKNOWN,
) -> OneStepVerdict:
    from . import smt
    from .lowering import emit_deployed_guards

    seps, counts = score_population(problem, W_proof, psi, population, fresh_pool)
    on_winning_seps = [s for s in seps if s.at_winning_state]
    base = dict(
        scope=GLOBAL,
        n_separating_decisions=counts["sep_on_winning"] if population else None,
        n_separating_decisions_in_scope=counts["sep_in_scope"] if population else None,
        n_states_scored=counts["states"] if population else None,
        n_winning_states_scored=counts["winning_states"] if population else None,
        n_decisions_scored=counts["decisions"] if population else None,
        separators=tuple(seps),
        w_eq_q_on_scope=w_eq_q,
    )
    if w_eq_q == PROVED and (not seps):
        return OneStepVerdict(
            on_winning=PROVED,
            on_scope=PROVED,
            method="W=Q shortcut: psi |= phi_W was already certified globally, so S_* = S_1 everywhere and the two certificates coincide",
            detail="no per-tool query was issued; the cheaper sufficient condition was available",
            **base,
        )
    g_star = emit_deployed_guards(problem.domain, W_proof, budget)
    g_one = emit_deployed_guards(problem.domain, psi, budget)
    per_tool: Dict[str, str] = {}
    worst_scope, worst_win = (PROVED, PROVED)
    unvalidated = False
    for t in problem.domain.controllable_tools:
        q = _closed(problem, t, implies(g_one[t.name], g_star[t.name]))
        r = smt.implies_valid(problem.domain.schema, Top(), q, smt_timeout_ms)
        if r.proved:
            per_tool[t.name] = PROVED
            continue
        rw = smt.implies_valid(problem.domain.schema, W_proof, q, smt_timeout_ms)
        if r.status == "COUNTEREXAMPLE":
            unvalidated = True
            per_tool[t.name] = f"{UNKNOWN} (scope-wide countermodel, not validated)"
            worst_scope = UNKNOWN
        else:
            per_tool[t.name] = f"{UNKNOWN} ({r.status}: {r.detail})"
            worst_scope = UNKNOWN
        if not rw.proved:
            if rw.status == "COUNTEREXAMPLE":
                unvalidated = True
            worst_win = UNKNOWN
    if on_winning_seps:
        worst_win = REFUTED
    if seps:
        worst_scope = REFUTED
    detail = f"{len(problem.domain.controllable_tools)} controllable tool schemas queried; G_a^* -> G_a^1 holds by construction (W subseteq Q, WP monotone), so only G_a^1 -> G_a^* is asked"
    if population:
        detail += f"; {counts['states']} concrete states scored by the definition ({counts['winning_states']} winning)"
    if unvalidated and worst_scope != REFUTED:
        detail += "; a solver countermodel exists and was NOT confirmed by the concrete evaluator, so it is recorded and the verdict stays UNKNOWN"
    return OneStepVerdict(
        on_winning=worst_win,
        on_scope=worst_scope,
        method="per-tool symbolic guard equivalence, plus a definitional concrete search",
        detail=detail,
        per_tool=per_tool,
        unvalidated_countermodel=unvalidated,
        **base,
    )


def check_finite(
    problem: Problem,
    W_proof: Formula,
    psi: Formula,
    population: Sequence[Instance],
    fresh_pool: Optional[Mapping[str, Sequence[object]]] = None,
    w_eq_q: str = UNKNOWN,
    detail: str = "",
) -> OneStepVerdict:
    if not population:
        return OneStepVerdict(
            on_winning=UNKNOWN,
            on_scope=UNKNOWN,
            scope=CERTIFIED_FINITE,
            method="exhaustive menu comparison on the certified finite scope",
            detail="empty population: refusing a vacuous equality (no evidence, not agreement)",
            n_separating_decisions=None,
            n_separating_decisions_in_scope=None,
            n_states_scored=0,
            w_eq_q_on_scope=w_eq_q,
        )
    seps, counts = score_population(problem, W_proof, psi, population, fresh_pool)
    on_win = [s for s in seps if s.at_winning_state]
    return OneStepVerdict(
        on_winning=REFUTED if on_win else PROVED,
        on_scope=REFUTED if seps else PROVED,
        scope=CERTIFIED_FINITE,
        method="exhaustive menu comparison on the certified finite scope",
        detail=(detail + "; " if detail else "")
        + f"{counts['states']} states ({counts['winning_states']} winning), {counts['decisions']} grounded decisions",
        n_separating_decisions=counts["sep_on_winning"],
        n_separating_decisions_in_scope=counts["sep_in_scope"],
        n_states_scored=counts["states"],
        n_winning_states_scored=counts["winning_states"],
        n_decisions_scored=counts["decisions"],
        separators=tuple(seps),
        w_eq_q_on_scope=w_eq_q,
    )


def check_finite_game(
    problem: Problem,
    game,
    psi: Formula,
    fresh_pool: Optional[Mapping[str, Sequence[object]]] = None,
    detail: str = "",
) -> OneStepVerdict:
    from .wp import eval_domain_for_wp

    ar = game.arena
    sem = Semantics(problem.domain, FreshSupply(fresh_pool, problem.rigid_set()))
    idx = [i for i in range(ar.size()) if ar.safe[i] and ar.expanded[i]]
    if not idx:
        return OneStepVerdict(
            on_winning=UNKNOWN,
            on_scope=UNKNOWN,
            scope=CERTIFIED_FINITE,
            method="exhaustive menu comparison against the solved finite quotient",
            detail="empty covered scope: refusing a vacuous equality (no evidence, not agreement)",
            n_separating_decisions=None,
            n_separating_decisions_in_scope=None,
            n_states_scored=0,
        )
    seps: List[Separator] = []
    n_states = n_win = n_dec = 0
    for i in idx:
        d = ar.states[i]
        winning = bool(game.win[i])
        star = {(c.tool, c.args) for c in game.permitted(d) or []}
        s1: List[Call] = []
        for a in sem.enabled(d):
            if not sem.domain.tool(a.tool).controllable:
                continue
            succ = list(sem.successors(d, a))
            if all(
                (
                    holds(s, psi, {}, eval_domain_for_wp(sem.domain, s, (), psi))
                    for s in succ
                )
            ):
                s1.append(a)
        n_states += 1
        n_win += int(winning)
        n_dec += len(s1) + len(
            [a for a in star if a not in {(c.tool, c.args) for c in s1}]
        )
        for a in s1:
            if (a.tool, a.args) in star:
                continue
            seps.append(
                Separator(
                    d,
                    a,
                    winning,
                    "tau(D,a) subseteq Q, but the exact solve does not permit it",
                )
            )
    on_win = [s for s in seps if s.at_winning_state]
    return OneStepVerdict(
        on_winning=REFUTED if on_win else PROVED,
        on_scope=REFUTED if seps else PROVED,
        scope=CERTIFIED_FINITE,
        method="exhaustive menu comparison against the solved finite quotient",
        detail=(detail + "; " if detail else "")
        + f"{n_states} covered states ({n_win} winning), {n_dec} grounded decisions",
        n_separating_decisions=len(on_win),
        n_separating_decisions_in_scope=len(seps),
        n_states_scored=n_states,
        n_winning_states_scored=n_win,
        n_decisions_scored=n_dec,
        separators=tuple(seps),
    )
