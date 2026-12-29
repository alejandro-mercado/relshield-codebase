"""Provide evaluate operations for relational shield synthesis."""

from __future__ import annotations
import itertools
from typing import (
    Dict,
    FrozenSet,
    Iterable,
    List,
    Mapping,
    Optional,
    Sequence,
    Set,
    Tuple,
)
from .formula import (
    Adom,
    And,
    Atom,
    AtLeast,
    Bot,
    Const,
    Eq,
    Exists,
    Formula,
    Forall,
    Not,
    Or,
    Term,
    Top,
    Var,
    free_vars,
)
from .instance import GENERIC, RIGID, Instance, Value

_MISSING = object()


def _restore(env: Dict[str, Value], name: str, saved: object) -> None:
    if saved is _MISSING:
        env.pop(name, None)
    else:
        env[name] = saved


class EvalDomain:

    def __init__(self, inst: Instance, extra: Mapping[str, Iterable[Value]] = ()):
        ad = inst.active_domain()
        self._ad: Dict[str, FrozenSet[Value]] = dict(ad)
        extra = dict(extra or {})
        self._dom: Dict[str, Tuple[Value, ...]] = {}
        for name, sort in inst.schema.sorts.items():
            if sort.kind == RIGID:
                vals = set(sort.values)
            else:
                vals = set(ad.get(name, frozenset()))
            vals |= set(extra.get(name, ()))
            self._dom[name] = tuple(sorted(vals, key=repr))

    def of(self, sort: str) -> Tuple[Value, ...]:
        return self._dom.get(sort, ())

    def adom_of(self, sort: str) -> FrozenSet[Value]:
        return self._ad.get(sort, frozenset())

    def as_dict(self) -> Dict[str, Tuple[Value, ...]]:
        return dict(self._dom)


def _eval_term(t: Term, env: Mapping[str, Value]) -> Value:
    if isinstance(t, Const):
        return t.value
    try:
        return env[t.name]
    except KeyError:
        raise KeyError(f"unbound variable {t.name}") from None


def holds(
    inst: Instance,
    f: Formula,
    env: Optional[Mapping[str, Value]] = None,
    dom: Optional[EvalDomain] = None,
) -> bool:
    env = dict(env or {})
    dom = dom or EvalDomain(inst)
    return _holds(inst, f, env, dom)


def _holds(inst: Instance, f: Formula, env: Dict[str, Value], dom: EvalDomain) -> bool:
    if isinstance(f, Top):
        return True
    if isinstance(f, Bot):
        return False
    if isinstance(f, Atom):
        args = tuple((_eval_term(t, env) for t in f.args))
        return args in inst.facts.get(f.rel, frozenset())
    if isinstance(f, Eq):
        return _eval_term(f.left, env) == _eval_term(f.right, env)
    if isinstance(f, Adom):
        return _eval_term(f.arg, env) in dom.adom_of(f.sort)
    if isinstance(f, Not):
        return not _holds(inst, f.sub, env, dom)
    if isinstance(f, And):
        return all((_holds(inst, s, env, dom) for s in f.subs))
    if isinstance(f, Or):
        return any((_holds(inst, s, env, dom) for s in f.subs))
    if isinstance(f, Forall):
        saved = env.get(f.var, _MISSING)
        try:
            for v in dom.of(f.sort):
                env[f.var] = v
                if not _holds(inst, f.body, env, dom):
                    return False
            return True
        finally:
            _restore(env, f.var, saved)
    if isinstance(f, Exists):
        saved = env.get(f.var, _MISSING)
        try:
            for v in dom.of(f.sort):
                env[f.var] = v
                if _holds(inst, f.body, env, dom):
                    return True
            return False
        finally:
            _restore(env, f.var, saved)
    if isinstance(f, AtLeast):
        if f.n <= 0:
            return True
        saved = env.get(f.var, _MISSING)
        try:
            count = 0
            for v in dom.of(f.sort):
                env[f.var] = v
                if _holds(inst, f.body, env, dom):
                    count += 1
                    if count >= f.n:
                        return True
            return False
        finally:
            _restore(env, f.var, saved)
    raise TypeError(f"unknown formula node {f!r}")


def answers(
    inst: Instance,
    f: Formula,
    variables: Sequence[Tuple[str, str]],
    env: Optional[Mapping[str, Value]] = None,
    dom: Optional[EvalDomain] = None,
) -> List[Tuple[Value, ...]]:
    base = dict(env or {})
    dom = dom or EvalDomain(inst)
    doms = [dom.of(s) for _, s in variables]
    out: List[Tuple[Value, ...]] = []
    for combo in itertools.product(*doms) if variables else [()]:
        e = dict(base)
        for (name, _), v in zip(variables, combo):
            e[name] = v
        if _holds(inst, f, e, dom):
            out.append(combo)
    return out
