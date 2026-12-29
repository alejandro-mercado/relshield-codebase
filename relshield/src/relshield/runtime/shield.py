"""Provide shield operations for relational shield synthesis."""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import Dict, List, Mapping, Optional, Sequence, Tuple
from ..logic.evaluate import EvalDomain, answers, holds
from ..logic.formula import And, Formula, Var, conj, free_vars, substitute
from ..logic.instance import Instance, Value
from ..semantics.concrete import Call
from ..spec.domain import Domain, Problem, ToolSpec
from ..synthesis.wp import eval_domain_for_wp, wp
from ..query import FactIndex
from ..query import rangeplan


class Shield:
    tier: str = "abstract"

    def permitted(self, inst: Instance) -> List[Call]:
        raise NotImplementedError

    def is_permitted(self, inst: Instance, call: Call) -> bool:
        raise NotImplementedError

    def is_winning(self, inst: Instance) -> bool:
        raise NotImplementedError


@dataclass
class SymbolicShield(Shield):
    domain: Domain
    W: Formula
    horizon: Optional[int] = None
    certificate: str = ""
    tier: str = "symbolic"
    backend: str = "relational"
    stats: "rangeplan.Stats" = field(default_factory=lambda: rangeplan.Stats())
    scope: str = "global"
    W_proof: Optional[Formula] = None
    coverage: Optional[object] = None
    deployment: Optional[object] = None
    identity_fast_path: bool = True
    norm_budget: Optional[object] = None

    def _build_guards(self, X: Formula) -> Tuple[Dict[str, Formula], Formula]:
        from ..synthesis.lowering import emit_deployed_guards

        gc = emit_deployed_guards(
            self.domain, X, self.norm_budget, identity_fast_path=self.identity_fast_path
        )
        return (gc, And(tuple((gc[t.name] for t in self.domain.controllable_tools))))

    def _guards(self) -> Dict[str, Formula]:
        if not hasattr(self, "_gcache"):
            pre = (
                getattr(self.deployment, "emitted_guards", None)
                if self.deployment
                else None
            )
            if pre is not None and set(pre) == {
                t.name for t in self.domain.controllable_tools
            }:
                self._gcache = dict(pre)
                self._gall = And(
                    tuple((pre[t.name] for t in self.domain.controllable_tools))
                )
            else:
                self._gcache, self._gall = self._build_guards(self.W)
        return self._gcache

    def _retained_guards(self) -> Dict[str, Formula]:
        if not hasattr(self, "_rcache"):
            self._rcache, self._rall = self._build_guards(self.W_proof)
        return self._rcache

    def covers(self, inst: Instance) -> bool:
        if self.coverage is None:
            return True
        if getattr(self, "_cov_key", None) is inst:
            return self._cov
        ok = bool(self.coverage.covers(inst))
        object.__setattr__(self, "_cov", ok)
        object.__setattr__(self, "_cov_key", inst)
        return ok

    def _W_for(self, inst: Instance) -> Formula:
        if self.coverage is None or self.W_proof is None or self.covers(inst):
            return self.W
        return self.W_proof

    def _representation(
        self, inst: Instance
    ) -> Tuple[Formula, Dict[str, Formula], Formula]:
        if self.coverage is None or self.covers(inst):
            self._guards()
            return (self.W, self._gcache, self._gall)
        self._retained_guards()
        return (self.W_proof, self._rcache, self._rall)

    def is_winning(self, inst: Instance) -> bool:
        W = self._W_for(inst)
        dom = eval_domain_for_wp(self.domain, inst, (), W)
        if self.backend == "reference":
            return holds(inst, W, {}, dom)

        return rangeplan.holds(inst, W, {}, dom, self.index_for(inst), self.stats)

    def permitted(self, inst: Instance) -> List[Call]:
        out: List[Call] = []
        _, guards, gall = self._representation(inst)
        dom = eval_domain_for_wp(self.domain, inst, (), gall)
        base = EvalDomain(inst)
        for t in self.domain.controllable_tools:
            g = guards[t.name]
            for tup in _answers_over(inst, g, t.params, base, dom):
                out.append(Call(t.name, tuple(tup)))
        return out

    def is_permitted(self, inst: Instance, call: Call) -> bool:
        t = self.domain.tool(call.tool)
        if not t.controllable:
            return False
        if len(call.args) != t.arity:
            return False
        ad = inst.active_domain()
        for (p, s), v in zip(t.params, call.args):
            if (
                v not in ad.get(s, frozenset())
                and v not in self.domain.schema.sorts[s].values
            ):
                return False
        env = {p: v for (p, _), v in zip(t.params, call.args)}
        g = self._representation(inst)[1][t.name]
        dom = eval_domain_for_wp(self.domain, inst, call.args, g)
        if self.backend == "reference":
            return holds(inst, g, env, dom)
        return rangeplan.holds(inst, g, env, dom, self.index_for(inst), self.stats)

    def index_for(self, inst: Instance) -> FactIndex:
        cached = getattr(self, "_idx", None)
        if cached is not None and self._idx_key is inst:
            return cached
        idx = FactIndex(inst)
        object.__setattr__(self, "_idx", idx)
        object.__setattr__(self, "_idx_key", inst)
        return idx

    iterates: Optional[List[Formula]] = None

    def forcing_rank(self, inst: Instance) -> Optional[int]:
        if not self.iterates:
            return None
        if not hasattr(self, "_itall"):
            self._itall = And(tuple(self.iterates))
        dom = eval_domain_for_wp(self.domain, inst, (), self._itall)
        for m, X in enumerate(self.iterates):
            if not holds(inst, X, {}, dom):
                return max(m - 1, 0)
        return None

    def explain(self, inst: Instance, call: Call) -> str:
        t = self.domain.tool(call.tool)
        if not t.controllable:
            return f"{call}: NOT AN AGENT CALL -- {t.name} is declared uncontrollable, so it is a transition the environment performs; the shield cannot block it, only stay safe under it"
        env = {p: v for (p, _), v in zip(t.params, call.args)}
        W = self._W_for(inst)
        g = wp(self.domain, t, W, identity_fast_path=self.identity_fast_path)
        dom = eval_domain_for_wp(self.domain, inst, call.args, g)
        if not holds(inst, t.guard, env, dom):
            return f"{call}: BLOCKED -- not enabled; the tool's own guard fails at this state"
        if not holds(inst, g, env, dom):
            rank = ""
            if self.iterates:
                for m in range(1, len(self.iterates)):
                    gm = wp(self.domain, t, self.iterates[m])
                    dm = eval_domain_for_wp(self.domain, inst, call.args, gm)
                    if not holds(inst, gm, env, dm):
                        rank = f"; some successor of this call is losing, and from it a violation of the policy can be forced within {m - 1} further step(s)"
                        break
            return f"{call}: BLOCKED -- enabled, but some possible effect leaves the winning region{rank}"
        return f"{call}: PERMITTED"


def _answers_over(
    inst: Instance,
    f: Formula,
    variables: Sequence[Tuple[str, str]],
    param_dom: EvalDomain,
    body_dom: EvalDomain,
) -> List[Tuple[Value, ...]]:
    import itertools

    doms = [param_dom.of(s) for _, s in variables]
    out: List[Tuple[Value, ...]] = []
    for combo in itertools.product(*doms) if variables else [()]:
        env = {name: v for (name, _), v in zip(variables, combo)}
        if holds(inst, f, env, body_dom):
            out.append(combo)
    return out


class OutsideCertifiedScope(RuntimeError):
    pass


@dataclass
class _CoveredShield(Shield):
    coverage: object = None
    strict: bool = False

    def covered(self, inst: Instance) -> bool:
        if self.coverage is None:
            return False
        if getattr(self, "_cov_key", None) is inst:
            return self._cov
        ok = bool(self.coverage.covers(inst))
        object.__setattr__(self, "_cov", ok)
        object.__setattr__(self, "_cov_key", inst)
        return ok

    covers = covered

    def scope_status(self, inst: Instance) -> str:
        return "IN_SCOPE" if self.covered(inst) else "OUTSIDE_CERTIFICATE"

    def _refuse(self, inst: Instance, what: str):
        if self.strict:
            raise OutsideCertifiedScope(
                f"{what}: this state is outside the {len(self.coverage or ())}-state certified scope of a finite certificate; the shield has no theorem here"
            )
        return None


@dataclass
class FiniteTableShield(_CoveredShield):
    game: object = None
    tier: str = "finite-table"

    def permitted(self, inst: Instance) -> List[Call]:
        if not self.covered(inst):
            self._refuse(inst, "permitted")
            return []
        return self.game.permitted(inst) or []

    def is_permitted(self, inst: Instance, call: Call) -> bool:
        if not self.covered(inst):
            self._refuse(inst, "is_permitted")
            return False
        return any(
            (c.tool == call.tool and c.args == call.args for c in self.permitted(inst))
        )

    def is_winning(self, inst: Instance) -> bool:
        if not self.covered(inst):
            self._refuse(inst, "is_winning")
            return False
        return bool(self.game.is_winning(inst))


@dataclass
class FiniteOneStepShield(_CoveredShield):
    domain: Domain = None
    guards: Optional[Dict[str, Formula]] = None
    table: object = None
    tier: str = "finite-one-step"
    backend: str = "relational"
    stats: "rangeplan.Stats" = field(default_factory=lambda: rangeplan.Stats())

    def _all(self) -> Formula:
        if not hasattr(self, "_gall"):
            object.__setattr__(
                self,
                "_gall",
                And(
                    tuple((self.guards[t.name] for t in self.domain.controllable_tools))
                ),
            )
        return self._gall

    def index_for(self, inst: Instance) -> FactIndex:
        cached = getattr(self, "_idx", None)
        if cached is not None and self._idx_key is inst:
            return cached
        idx = FactIndex(inst)
        object.__setattr__(self, "_idx", idx)
        object.__setattr__(self, "_idx_key", inst)
        return idx

    def permitted(self, inst: Instance) -> List[Call]:
        if not self.covered(inst):
            self._refuse(inst, "permitted")
            return []
        out: List[Call] = []
        dom = eval_domain_for_wp(self.domain, inst, (), self._all())
        base = EvalDomain(inst)
        for t in self.domain.controllable_tools:
            for tup in _answers_over(inst, self.guards[t.name], t.params, base, dom):
                out.append(Call(t.name, tuple(tup)))
        return out

    def is_permitted(self, inst: Instance, call: Call) -> bool:
        if not self.covered(inst):
            self._refuse(inst, "is_permitted")
            return False
        t = self.domain.tool(call.tool)
        if not t.controllable or len(call.args) != t.arity:
            return False
        ad = inst.active_domain()
        for (p, srt), v in zip(t.params, call.args):
            if (
                v not in ad.get(srt, frozenset())
                and v not in self.domain.schema.sorts[srt].values
            ):
                return False
        env = {p: v for (p, _), v in zip(t.params, call.args)}
        g = self.guards[t.name]
        dom = eval_domain_for_wp(self.domain, inst, call.args, g)
        if self.backend == "reference":
            return holds(inst, g, env, dom)
        return rangeplan.holds(inst, g, env, dom, self.index_for(inst), self.stats)

    def is_winning(self, inst: Instance) -> bool:
        if not self.covered(inst):
            self._refuse(inst, "is_winning")
            return False
        return bool(self.table.is_winning(inst))


@dataclass
class GameShieldAdapter(Shield):
    game: object
    tier: str = "game"

    def permitted(self, inst: Instance) -> List[Call]:
        r = self.game.permitted(inst)
        if r is None:
            raise KeyError("state is outside the synthesized arena")
        return r

    def is_permitted(self, inst: Instance, call: Call) -> bool:
        return any(
            (c.tool == call.tool and c.args == call.args for c in self.permitted(inst))
        )

    def is_winning(self, inst: Instance) -> bool:
        r = self.game.is_winning(inst)
        if r is None:
            raise KeyError("state is outside the synthesized arena")
        return r
