"""Provide adom operations for relational shield synthesis."""

from __future__ import annotations
from dataclasses import dataclass
from typing import Dict, FrozenSet, List, Optional, Tuple
from ..logic.formula import (
    Adom,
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
    Term,
    Top,
    Var,
    free_vars,
    size,
    substitute,
)
from ..logic.instance import GENERIC, Schema
from ..logic.simplify import alpha_key

PROBE = "__adom$probe"


@dataclass(frozen=True)
class Shapes:
    by_key: Dict[str, str]
    by_size: Dict[int, Tuple[str, ...]]

    def __bool__(self) -> bool:
        return bool(self.by_key)


def shapes_of(schema: Schema) -> Shapes:
    hit = _SHAPES.get(id(schema))
    if hit is not None and hit[0] is schema:
        return hit[1]
    from .normalize import pass_a
    from .wp import pre_adom

    by_key: Dict[str, str] = {}
    by_size: Dict[int, List[str]] = {}
    for name, s in schema.sorts.items():
        if s.kind != GENERIC:
            continue
        f = pass_a(pre_adom(schema, name, PROBE), schema)
        k = alpha_key(f)
        by_key.setdefault(k, name)
        by_size.setdefault(size(f), []).append(name)
    out = Shapes(by_key, {n: tuple(v) for n, v in by_size.items()})
    _SHAPES[id(schema)] = (schema, out)
    return out


_SHAPES: Dict[int, Tuple[Schema, Shapes]] = {}


def _memoise(
    f: Formula,
    sizes: Dict[int, int],
    fvs: Dict[int, FrozenSet[str]],
    keep: List[Formula],
) -> Tuple[int, FrozenSet[str]]:
    hit = sizes.get(id(f))
    if hit is not None:
        return (hit, fvs[id(f)])
    keep.append(f)
    if isinstance(f, (Top, Bot)):
        n, v = (1, frozenset())
    elif isinstance(f, Atom):
        n, v = (size(f), free_vars(f))
    elif isinstance(f, Eq):
        n, v = (3, free_vars(f))
    elif isinstance(f, Adom):
        n, v = (2, free_vars(f))
    elif isinstance(f, Not):
        sn, sv = _memoise(f.sub, sizes, fvs, keep)
        n, v = (1 + sn, sv)
    elif isinstance(f, (And, Or)):
        n, v = (1, frozenset())
        for s in f.subs:
            sn, sv = _memoise(s, sizes, fvs, keep)
            n += sn
            v |= sv
    elif isinstance(f, (Forall, Exists, AtLeast)):
        sn, sv = _memoise(f.body, sizes, fvs, keep)
        n, v = (2 + sn, sv - {f.var})
    else:
        raise TypeError(f"unknown formula node {f!r}")
    sizes[id(f)] = n
    fvs[id(f)] = v
    return (n, v)


def compact(schema: Schema, f: Formula) -> Formula:
    sh = shapes_of(schema)
    if not sh:
        return f
    sizes: Dict[int, int] = {}
    fvs: Dict[int, FrozenSet[str]] = {}
    keep: List[Formula] = []
    _memoise(f, sizes, fvs, keep)
    return _compact(f, sh, sizes, fvs)


def _match(g: Formula, sh: Shapes, n: int, v: FrozenSet[str]) -> Optional[Adom]:
    cand = sh.by_size.get(n)
    if not cand or len(v) != 1:
        return None
    x = next(iter(v))
    probed = g if x == PROBE else substitute(g, {x: Var(PROBE)})
    sort = sh.by_key.get(alpha_key(probed))
    if sort is None or sort not in cand:
        return None
    return Adom(sort, Var(x))


def _compact(
    f: Formula, sh: Shapes, sizes: Dict[int, int], fvs: Dict[int, FrozenSet[str]]
) -> Formula:
    hit = _match(f, sh, sizes[id(f)], fvs[id(f)])
    if hit is not None:
        return hit
    if isinstance(f, (Top, Bot, Atom, Eq, Adom)):
        return f
    if isinstance(f, Not):
        s = _compact(f.sub, sh, sizes, fvs)
        return f if s is f.sub else Not(s)
    if isinstance(f, (And, Or)):
        subs = tuple((_compact(s, sh, sizes, fvs) for s in f.subs))
        if all((a is b for a, b in zip(subs, f.subs))):
            return f
        return And(subs) if isinstance(f, And) else Or(subs)
    if isinstance(f, (Forall, Exists, AtLeast)):
        b = _compact(f.body, sh, sizes, fvs)
        if b is f.body:
            return f
        if isinstance(f, Forall):
            return Forall(f.var, f.sort, b, f.rng)
        if isinstance(f, Exists):
            return Exists(f.var, f.sort, b, f.rng)
        return AtLeast(f.n, f.var, f.sort, b, f.rng)
    raise TypeError(f"unknown formula node {f!r}")


def expand(schema: Schema, f: Formula) -> Formula:
    from ..logic.relativise import occurs

    if isinstance(f, Adom):
        return substitute(occurs(schema, f.sort, PROBE), {PROBE: f.arg})
    if isinstance(f, (Top, Bot, Atom, Eq)):
        return f
    if isinstance(f, Not):
        s = expand(schema, f.sub)
        return f if s is f.sub else Not(s)
    if isinstance(f, (And, Or)):
        subs = tuple((expand(schema, s) for s in f.subs))
        if all((a is b for a, b in zip(subs, f.subs))):
            return f
        return And(subs) if isinstance(f, And) else Or(subs)
    if isinstance(f, (Forall, Exists, AtLeast)):
        b = expand(schema, f.body)
        if b is f.body:
            return f
        if isinstance(f, Forall):
            return Forall(f.var, f.sort, b, f.rng)
        if isinstance(f, Exists):
            return Exists(f.var, f.sort, b, f.rng)
        return AtLeast(f.n, f.var, f.sort, b, f.rng)
    raise TypeError(f"unknown formula node {f!r}")


def count(f: Formula) -> int:
    if isinstance(f, Adom):
        return 1
    if isinstance(f, (Top, Bot, Atom, Eq)):
        return 0
    if isinstance(f, Not):
        return count(f.sub)
    if isinstance(f, (And, Or)):
        return sum((count(s) for s in f.subs))
    if isinstance(f, (Forall, Exists, AtLeast)):
        return count(f.body)
    raise TypeError(f"unknown formula node {f!r}")
