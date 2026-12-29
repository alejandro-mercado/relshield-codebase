"""Provide relativise operations for relational shield synthesis."""

from __future__ import annotations
from .formula import (
    And,
    Atom,
    AtLeast,
    Bot,
    Eq,
    Exists,
    Formula,
    Forall,
    Not,
    Or,
    Top,
    Var,
    conj,
    disj,
    implies,
)
from .formula import ADOM_RANGE, EXT_RANGE
from .instance import GENERIC, Schema


def occurs(schema: Schema, sort: str, var: str) -> Formula:
    parts = []
    n = 0
    for rel, sig in schema.relations.items():
        for pos, s in enumerate(sig):
            if s != sort:
                continue
            names = [f"__oc{n}_{i}" for i in range(len(sig))]
            n += 1
            args = [Var(var) if i == pos else Var(nm) for i, nm in enumerate(names)]
            body: Formula = Atom(rel, tuple(args))
            for i, (nm, si) in enumerate(zip(names, sig)):
                if i == pos:
                    continue
                body = Exists(nm, si, body)
            parts.append(body)
    return disj(*parts) if parts else Bot()


def explicit_adom(schema: Schema, f: Formula) -> Formula:
    if isinstance(f, (Top, Bot, Atom, Eq)):
        return f
    if isinstance(f, Not):
        return Not(explicit_adom(schema, f.sub))
    if isinstance(f, And):
        return And(tuple((explicit_adom(schema, s) for s in f.subs)))
    if isinstance(f, Or):
        return Or(tuple((explicit_adom(schema, s) for s in f.subs)))
    if isinstance(f, (Forall, Exists, AtLeast)):
        inner = explicit_adom(schema, f.body)
        if schema.sorts[f.sort].kind != GENERIC or f.rng != ADOM_RANGE:
            if isinstance(f, Forall):
                return Forall(f.var, f.sort, inner, f.rng)
            if isinstance(f, Exists):
                return Exists(f.var, f.sort, inner, f.rng)
            return AtLeast(f.n, f.var, f.sort, inner, f.rng)
        g = occurs(schema, f.sort, f.var)
        if isinstance(f, Forall):
            return Forall(f.var, f.sort, implies(g, inner))
        if isinstance(f, Exists):
            return Exists(f.var, f.sort, conj(g, inner))
        return AtLeast(f.n, f.var, f.sort, conj(g, inner))
    raise TypeError(f"unknown formula node {f!r}")
