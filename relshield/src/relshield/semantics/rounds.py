"""Implement rounds for RelShield."""

from __future__ import annotations
from typing import Iterable, List, Optional, Sequence
from ..logic.evaluate import EvalDomain, answers
from ..logic.instance import Instance
from ..spec.domain import Domain
from .concrete import Call, FreshSupply, Semantics


class RoundSemantics(Semantics):

    def __init__(
        self,
        domain: Domain,
        scheduled: Iterable[str],
        fresh: Optional[FreshSupply] = None,
        include_intermediate: bool = True,
        max_bundle: int = 4096,
    ) -> None:
        super().__init__(domain, fresh)
        self.scheduled = frozenset(scheduled)
        self.include_intermediate = include_intermediate
        self.max_bundle = max_bundle
        names = {t.name for t in domain.tools}
        unknown = self.scheduled - names
        if unknown:
            raise ValueError(f"scheduled tools not in the domain: {sorted(unknown)}")
        bad = [n for n in sorted(self.scheduled) if domain.tool(n).controllable]
        if bad:
            raise ValueError(
                f"scheduled tools must be declared controllable=False (they are the external actor's, not the agent's): {bad}"
            )
        async_left = sorted(
            (
                t.name
                for t in domain.tools
                if not t.controllable and t.name not in self.scheduled
            )
        )
        if async_left and self.scheduled:
            raise ValueError(
                f"RoundSemantics adopts the atomicity hypothesis: macro-transitions are atomic with respect to Gamma_u.  This domain has both scheduled tools {sorted(self.scheduled)} and genuinely asynchronous ones {async_left}, so the Gamma_u-closure conjunct would also be needed at every intermediate state."
            )

    def enabled(self, inst: Instance) -> List[Call]:
        return [c for c in super().enabled(inst) if c.tool not in self.scheduled]

    def responses(self, inst: Instance) -> List[Call]:
        out: List[Call] = []
        dom = EvalDomain(inst)
        for name in sorted(self.scheduled):
            t = self.domain.tool(name)
            for tup in answers(inst, t.guard, t.params, dom=dom):
                out.append(Call(t.name, tuple(tup)))
        return out

    def successors(self, inst: Instance, call: Call) -> List[Instance]:
        if call.tool in self.scheduled:
            raise ValueError(
                f"{call.tool} is folded into the outcome bundle and is not a call of the round interface"
            )
        seeds = super().successors(inst, call)
        seen = {}
        maximal = {}
        frontier: List[Instance] = list(seeds)
        while frontier:
            d = frontier.pop()
            k = d.key()
            if k in seen:
                continue
            if len(seen) >= self.max_bundle:
                raise RuntimeError(
                    f"response closure of {call} exceeded max_bundle={self.max_bundle}"
                )
            seen[k] = d
            moved = False
            for u in self.responses(d):
                for s in super().successors(d, u):
                    if s.key() != k:
                        moved = True
                    frontier.append(s)
            if not moved:
                maximal[k] = d
        return (
            list(seen.values()) if self.include_intermediate else list(maximal.values())
        )


def round_arena(
    problem,
    scheduled: Sequence[str],
    *,
    include_intermediate: bool = True,
    fresh_pool=None,
    quotient: bool = True,
    max_states: int = 20000,
):
    from ..synthesis.game import ArenaBuilder

    b = ArenaBuilder(
        problem, fresh_pool=fresh_pool, quotient=quotient, max_states=max_states
    )
    b.sem = RoundSemantics(
        problem.domain,
        scheduled,
        FreshSupply(fresh_pool, problem.rigid_set()),
        include_intermediate=include_intermediate,
    )
    return b.build()
