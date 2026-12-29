"""Provide rangeplan operations for relational shield synthesis."""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple
from ..logic.evaluate import EvalDomain, _eval_term
from ..logic.formula import (
    Adom,
    And,
    Atom,
    AtLeast,
    Bot,
    Const,
    Eq,
    Exists,
    Forall,
    Formula,
    Not,
    Or,
    Term,
    Top,
    Var,
)
from ..logic.instance import Instance, Value
from .index import FactIndex

_MISSING = object()


@dataclass
class Stats:
    generated: int = 0
    enumerated: int = 0
    candidates: int = 0
    notes: List[str] = field(default_factory=list)

    @property
    def range_restricted_fraction(self) -> float:
        total = self.generated + self.enumerated
        return self.generated / total if total else 1.0


def _conjuncts(f: Formula, var: str) -> List[Formula]:
    out: List[Formula] = []
    stack = [f]
    while stack:
        g = stack.pop()
        if isinstance(g, And):
            stack.extend(g.subs)
        elif isinstance(g, Exists) and g.var != var:
            stack.append(g.body)
        else:
            out.append(g)
    return out


def _implication_antecedent(f: Formula) -> Optional[Formula]:
    if isinstance(f, Or) and len(f.subs) >= 2:
        for s in f.subs:
            if isinstance(s, Not):
                return s.sub
    return None


@dataclass(frozen=True)
class _Generator:
    rel: str
    pos: int
    bound_pos: Tuple[int, ...]
    bound_terms: Tuple[Term, ...]


def _generator_for(f: Formula, var: str, bound: Set[str]) -> Optional[_Generator]:
    best: Optional[_Generator] = None
    for c in _conjuncts(f, var):
        if not isinstance(c, Atom):
            continue
        idxs = [i for i, a in enumerate(c.args) if isinstance(a, Var) and a.name == var]
        if not idxs:
            continue
        bpos, bterms = ([], [])
        for i, a in enumerate(c.args):
            if i in idxs:
                continue
            if isinstance(a, Const) or (isinstance(a, Var) and a.name in bound):
                bpos.append(i)
                bterms.append(a)
        cand = _Generator(c.rel, idxs[0], tuple(bpos), tuple(bterms))
        if best is None or len(cand.bound_pos) > len(best.bound_pos):
            best = cand
    return best


def _candidates(
    gen: _Generator, env: Mapping[str, Value], idx: FactIndex
) -> List[Value]:
    vals = [_eval_term(t, env) for t in gen.bound_terms]
    seen: Set[Value] = set()
    out: List[Value] = []
    for t in idx.matching(gen.rel, gen.bound_pos, vals):
        v = t[gen.pos]
        if v not in seen:
            seen.add(v)
            out.append(v)
    return out


def _restore(env: Dict[str, Value], name: str, saved: object) -> None:
    if saved is _MISSING:
        env.pop(name, None)
    else:
        env[name] = saved


def _bindings(
    var: str,
    sort: str,
    body: Formula,
    env: Dict[str, Value],
    dom: EvalDomain,
    idx: FactIndex,
    stats: Stats,
    antecedent: Optional[Formula] = None,
    universal: bool = False,
) -> Iterable[Value]:
    if universal:
        if antecedent is None:
            stats.enumerated += 1
            vals = dom.of(sort)
            stats.candidates += len(vals)
            return vals
        source = antecedent
    else:
        source = body
    gen = _generator_for(source, var, set(env))
    if gen is not None:
        vals = _candidates(gen, env, idx)
        stats.generated += 1
        stats.candidates += len(vals)
        return vals
    stats.enumerated += 1
    vals = dom.of(sort)
    stats.candidates += len(vals)
    return vals


def holds(
    inst: Instance,
    f: Formula,
    env: Optional[Mapping[str, Value]] = None,
    dom: Optional[EvalDomain] = None,
    idx: Optional[FactIndex] = None,
    stats: Optional[Stats] = None,
) -> bool:
    e = dict(env or {})
    dom = dom or EvalDomain(inst)
    idx = idx if idx is not None else FactIndex(inst)
    return _holds(inst, f, e, dom, idx, stats or Stats())


def _holds(
    inst: Instance,
    f: Formula,
    env: Dict[str, Value],
    dom: EvalDomain,
    idx: FactIndex,
    st: Stats,
) -> bool:
    if isinstance(f, Top):
        return True
    if isinstance(f, Bot):
        return False
    if isinstance(f, Atom):
        return idx.contains(f.rel, tuple((_eval_term(t, env) for t in f.args)))
    if isinstance(f, Eq):
        return _eval_term(f.left, env) == _eval_term(f.right, env)
    if isinstance(f, Adom):
        return _eval_term(f.arg, env) in dom.adom_of(f.sort)
    if isinstance(f, Not):
        return not _holds(inst, f.sub, env, dom, idx, st)
    if isinstance(f, And):
        return all((_holds(inst, s, env, dom, idx, st) for s in f.subs))
    if isinstance(f, Or):
        return any((_holds(inst, s, env, dom, idx, st) for s in f.subs))
    if isinstance(f, Exists):
        saved = env.get(f.var, _MISSING)
        try:
            for v in _bindings(f.var, f.sort, f.body, env, dom, idx, st):
                env[f.var] = v
                if _holds(inst, f.body, env, dom, idx, st):
                    return True
            return False
        finally:
            _restore(env, f.var, saved)
    if isinstance(f, Forall):
        ante = _implication_antecedent(f.body)
        saved = env.get(f.var, _MISSING)
        try:
            for v in _bindings(
                f.var,
                f.sort,
                f.body,
                env,
                dom,
                idx,
                st,
                antecedent=ante,
                universal=True,
            ):
                env[f.var] = v
                if not _holds(inst, f.body, env, dom, idx, st):
                    return False
            return True
        finally:
            _restore(env, f.var, saved)
    if isinstance(f, AtLeast):
        if f.n <= 0:
            return True
        saved = env.get(f.var, _MISSING)
        try:
            count = 0
            for v in _bindings(f.var, f.sort, f.body, env, dom, idx, st):
                env[f.var] = v
                if _holds(inst, f.body, env, dom, idx, st):
                    count += 1
                    if count >= f.n:
                        return True
            return False
        finally:
            _restore(env, f.var, saved)
    raise TypeError(f"unknown formula node {f!r}")
