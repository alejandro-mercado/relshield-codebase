"""Provide concrete operations for relational shield synthesis."""

from __future__ import annotations
import itertools
from dataclasses import dataclass
from typing import (
    Dict,
    FrozenSet,
    Iterable,
    Iterator,
    List,
    Mapping,
    Optional,
    Sequence,
    Tuple,
)
from ..logic.evaluate import EvalDomain, answers, holds
from ..logic.formula import Const, Formula, Var, substitute
from ..logic.instance import GENERIC, RIGID, Instance, Value
from ..spec.domain import Assign, Branch, Domain, ToolSpec


@dataclass(frozen=True)
class Call:
    tool: str
    args: Tuple[Value, ...]

    def __str__(self) -> str:
        return f"{self.tool}({', '.join(map(str, self.args))})"

    def rename(self, m: Mapping[Value, Value]) -> "Call":
        return Call(self.tool, tuple((m.get(a, a) for a in self.args)))


class FreshSupply:

    def __init__(
        self,
        pool: Optional[Mapping[str, Sequence[Value]]] = None,
        reserved: Iterable[Value] = (),
    ) -> None:
        self.pool = dict(pool or {})
        self.reserved: FrozenSet[Value] = frozenset(reserved)
        self._n = 0

    def take(self, sort: str, used: FrozenSet[Value], k: int) -> List[List[Value]]:
        cand = [v for v in self.pool.get(sort, ()) if v not in used]
        if not cand:
            out = []
            i = 0
            while len(out) < k:
                v = f"#{sort}{i}"
                if v not in used and v not in self.reserved:
                    out.append(v)
                i += 1
            return [out]
        return [list(c) for c in itertools.permutations(cand, k)] or [[]]


class Semantics:

    def __init__(self, domain: Domain, fresh: Optional[FreshSupply] = None) -> None:
        self.domain = domain
        self.fresh = fresh or FreshSupply()

    def enabled(self, inst: Instance) -> List[Call]:
        out: List[Call] = []
        dom = EvalDomain(inst)
        for t in self.domain.tools:
            for tup in answers(inst, t.guard, t.params, dom=dom):
                out.append(Call(t.name, tuple(tup)))
        return out

    def enabled_controllable(self, inst: Instance) -> List[Call]:
        return [c for c in self.enabled(inst) if self.domain.tool(c.tool).controllable]

    def enabled_uncontrollable(self, inst: Instance) -> List[Call]:
        return [
            c for c in self.enabled(inst) if not self.domain.tool(c.tool).controllable
        ]

    def is_enabled(self, inst: Instance, call: Call) -> bool:
        t = self.domain.tool(call.tool)
        if len(call.args) != t.arity:
            return False
        env = {p: v for (p, _), v in zip(t.params, call.args)}
        return holds(inst, t.guard, env)

    def successors(self, inst: Instance, call: Call) -> List[Instance]:
        t = self.domain.tool(call.tool)
        base_env = {p: v for (p, _), v in zip(t.params, call.args)}
        out: List[Instance] = []
        seen = set()
        used = (
            set(inst.adom_all()) | set(self.domain.schema.rigid_values) | set(call.args)
        )
        for b in t.branches:
            if not holds(inst, b.pre, base_env):
                continue
            choose_vars = list(b.choose)
            chosen_tuples = (
                answers(inst, b.choose_cond, tuple(choose_vars), env=base_env)
                if choose_vars
                else [()]
            )
            by_sort: Dict[str, List[str]] = {}
            for v, s in b.fresh:
                by_sort.setdefault(s, []).append(v)
            fresh_options: List[List[Tuple[str, Value]]] = [[]]
            for s, vars_ in by_sort.items():
                combos = self.fresh.take(s, frozenset(used), len(vars_))
                fresh_options = [
                    prev + list(zip(vars_, c)) for prev in fresh_options for c in combos
                ]
            env_sorts = {p: s for p, s in t.params}
            env_sorts.update({v: s for v, s in b.choose})
            env_sorts.update({v: s for v, s in b.fresh})
            for ctup in chosen_tuples:
                for fassign in fresh_options:
                    env = dict(base_env)
                    for (v, _), val in zip(choose_vars, ctup):
                        env[v] = val
                    env.update(dict(fassign))
                    succ = self._apply(inst, b, env, env_sorts)
                    k = succ.key()
                    if k not in seen:
                        seen.add(k)
                        out.append(succ)
        return out

    def _apply(
        self,
        inst: Instance,
        branch: Branch,
        env: Mapping[str, Value],
        env_sorts: Mapping[str, str],
    ) -> Instance:
        schema = self.domain.schema
        extra: Dict[str, List[Value]] = {}
        for name, val in env.items():
            s = env_sorts.get(name)
            if s:
                extra.setdefault(s, []).append(val)
        dom = EvalDomain(inst, extra)
        resolved = branch.resolved_assign(schema)
        facts: Dict[str, set] = {}
        for rel, sig in schema.relations.items():
            a = resolved[rel]
            body = substitute(a.body, {p: Var(f"@{p}") for p in a.params})
            vars_ = tuple(((f"@{p}", s) for p, s in zip(a.params, sig)))
            rows = answers(inst, body, vars_, env=dict(env), dom=dom)
            facts[rel] = set(rows)
        return Instance.build(schema, facts)

    def raw_step(self, inst: Instance) -> List[Instance]:
        out: List[Instance] = []
        seen = set()
        for a in self.enabled(inst):
            for s in self.successors(inst, a):
                if s.key() not in seen:
                    seen.add(s.key())
                    out.append(s)
        return out
