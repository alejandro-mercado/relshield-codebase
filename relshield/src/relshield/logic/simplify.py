"""Provide simplify operations for relational shield synthesis."""

from __future__ import annotations
from typing import List, Tuple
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
    Top,
    Var,
    free_vars,
    substitute,
)


def simplify(f: Formula) -> Formula:
    if isinstance(f, (Top, Bot, Atom, Adom)):
        return f
    if isinstance(f, Eq):
        if isinstance(f.left, Const) and isinstance(f.right, Const):
            return Top() if f.left.value == f.right.value else Bot()
        if (
            isinstance(f.left, Var)
            and isinstance(f.right, Var)
            and (f.left.name == f.right.name)
        ):
            return Top()
        return f
    if isinstance(f, Not):
        s = simplify(f.sub)
        if isinstance(s, Top):
            return Bot()
        if isinstance(s, Bot):
            return Top()
        if isinstance(s, Not):
            return s.sub
        return Not(s)
    if isinstance(f, And):
        out: List[Formula] = []
        for s in (simplify(x) for x in f.subs):
            if isinstance(s, Top):
                continue
            if isinstance(s, Bot):
                return Bot()
            if isinstance(s, And):
                out.extend(s.subs)
            else:
                out.append(s)
        out = _dedup(out)
        if any((_is_negation(a, b) for a in out for b in out)):
            return Bot()
        if not out:
            return Top()
        return out[0] if len(out) == 1 else And(tuple(out))
    if isinstance(f, Or):
        out = []
        for s in (simplify(x) for x in f.subs):
            if isinstance(s, Bot):
                continue
            if isinstance(s, Top):
                return Top()
            if isinstance(s, Or):
                out.extend(s.subs)
            else:
                out.append(s)
        out = _dedup(out)
        if any((_is_negation(a, b) for a in out for b in out)):
            return Top()
        if not out:
            return Bot()
        return out[0] if len(out) == 1 else Or(tuple(out))
    if isinstance(f, Forall):
        b = simplify(f.body)
        if isinstance(b, (Top, Bot)):
            return b if isinstance(b, Top) else Forall(f.var, f.sort, b, f.rng)
        if f.var not in free_vars(b):
            return (
                b if _domain_nonempty_irrelevant(b) else Forall(f.var, f.sort, b, f.rng)
            )
        return Forall(f.var, f.sort, b, f.rng)
    if isinstance(f, Exists):
        b = simplify(f.body)
        if isinstance(b, Bot):
            return Bot()
        return Exists(f.var, f.sort, b, f.rng)
    if isinstance(f, AtLeast):
        if f.n <= 0:
            return Top()
        b = simplify(f.body)
        if isinstance(b, Bot):
            return Bot()
        return AtLeast(f.n, f.var, f.sort, b, f.rng)
    raise TypeError(f"unknown formula node {f!r}")


def _domain_nonempty_irrelevant(b: Formula) -> bool:
    return False


def _dedup(items: List[Formula]) -> List[Formula]:
    out: List[Formula] = []
    seen = set()
    for x in items:
        k = repr(x)
        if k not in seen:
            seen.add(k)
            out.append(x)
    return out


def _is_negation(a: Formula, b: Formula) -> bool:
    return isinstance(b, Not) and repr(b.sub) == repr(a)


def alpha_key(f: Formula) -> str:
    return _alpha(f, {}, [0])


def _alpha(f: Formula, env: dict, ctr: List[int]) -> str:
    if isinstance(f, Top):
        return "T"
    if isinstance(f, Bot):
        return "F"
    if isinstance(f, Atom):
        return f"R[{f.rel}]({','.join((_at(t, env) for t in f.args))})"
    if isinstance(f, Eq):
        return f"=({_at(f.left, env)},{_at(f.right, env)})"
    if isinstance(f, Adom):
        return f"Adom[{f.sort}]({_at(f.arg, env)})"
    if isinstance(f, Not):
        return f"~({_alpha(f.sub, env, ctr)})"
    if isinstance(f, And):
        return "&(" + ",".join(sorted((_alpha(s, env, ctr) for s in f.subs))) + ")"
    if isinstance(f, Or):
        return "|(" + ",".join(sorted((_alpha(s, env, ctr) for s in f.subs))) + ")"
    if isinstance(f, (Forall, Exists, AtLeast)):
        ctr[0] += 1
        nm = f"#{ctr[0]}"
        e2 = dict(env)
        e2[f.var] = nm
        head = {"Forall": "A", "Exists": "E"}.get(
            type(f).__name__, f"C{getattr(f, 'n', 0)}"
        )
        return f"{head}[{f.sort}/{f.rng}]({_alpha(f.body, e2, ctr)})"
    raise TypeError(f"unknown formula node {f!r}")


def _at(t, env) -> str:
    if isinstance(t, Const):
        return f"c:{t.value!r}"
    return env.get(t.name, f"v:{t.name}")
