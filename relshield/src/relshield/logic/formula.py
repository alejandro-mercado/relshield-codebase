"""Define first-order formulas and syntax operations."""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import FrozenSet, Mapping, Sequence, Tuple, Union


@dataclass(frozen=True)
class Var:
    name: str

    def __str__(self) -> str:
        return self.name


@dataclass(frozen=True)
class Const:
    value: object

    def __str__(self) -> str:
        return repr(self.value)


Term = Union[Var, Const]


def term_vars(t: Term) -> FrozenSet[str]:
    return frozenset({t.name}) if isinstance(t, Var) else frozenset()


ADOM_RANGE = "adom"
EXT_RANGE = "ext"
FRESH_RANGE = "fresh"


@dataclass(frozen=True)
class Top:

    def __str__(self) -> str:
        return "true"


@dataclass(frozen=True)
class Bot:

    def __str__(self) -> str:
        return "false"


@dataclass(frozen=True)
class Atom:
    rel: str
    args: Tuple[Term, ...]

    def __str__(self) -> str:
        return f"{self.rel}({', '.join(map(str, self.args))})"


@dataclass(frozen=True)
class Eq:
    left: Term
    right: Term

    def __str__(self) -> str:
        return f"{self.left} = {self.right}"


@dataclass(frozen=True)
class Adom:
    sort: str
    arg: Term

    def __str__(self) -> str:
        return f"Adom_{self.sort}({self.arg})"


@dataclass(frozen=True)
class Not:
    sub: "Formula"

    def __str__(self) -> str:
        return f"~({self.sub})"


@dataclass(frozen=True)
class And:
    subs: Tuple["Formula", ...]

    def __str__(self) -> str:
        return "(" + " & ".join(map(str, self.subs)) + ")" if self.subs else "true"


@dataclass(frozen=True)
class Or:
    subs: Tuple["Formula", ...]

    def __str__(self) -> str:
        return "(" + " | ".join(map(str, self.subs)) + ")" if self.subs else "false"


@dataclass(frozen=True)
class Forall:
    var: str
    sort: str
    body: "Formula"
    rng: str = ADOM_RANGE

    def __str__(self) -> str:
        mark = "" if self.rng == ADOM_RANGE else f"/{self.rng}"
        return f"(A{mark} {self.var}:{self.sort}. {self.body})"


@dataclass(frozen=True)
class Exists:
    var: str
    sort: str
    body: "Formula"
    rng: str = ADOM_RANGE

    def __str__(self) -> str:
        mark = "" if self.rng == ADOM_RANGE else f"/{self.rng}"
        return f"(E{mark} {self.var}:{self.sort}. {self.body})"


@dataclass(frozen=True)
class AtLeast:
    n: int
    var: str
    sort: str
    body: "Formula"
    rng: str = ADOM_RANGE

    def __str__(self) -> str:
        return f"(#>={self.n} {self.var}:{self.sort}. {self.body})"


Formula = Union[Top, Bot, Atom, Eq, Adom, Not, And, Or, Forall, Exists, AtLeast]


def implies(a: Formula, b: Formula) -> Formula:
    return Or((Not(a), b))


def iff(a: Formula, b: Formula) -> Formula:
    return And((implies(a, b), implies(b, a)))


def conj(*fs: Formula) -> Formula:
    flat: list[Formula] = []
    for f in fs:
        if isinstance(f, Top):
            continue
        if isinstance(f, Bot):
            return Bot()
        if isinstance(f, And):
            flat.extend(f.subs)
        else:
            flat.append(f)
    if not flat:
        return Top()
    if len(flat) == 1:
        return flat[0]
    return And(tuple(flat))


def disj(*fs: Formula) -> Formula:
    flat: list[Formula] = []
    for f in fs:
        if isinstance(f, Bot):
            continue
        if isinstance(f, Top):
            return Top()
        if isinstance(f, Or):
            flat.extend(f.subs)
        else:
            flat.append(f)
    if not flat:
        return Bot()
    if len(flat) == 1:
        return flat[0]
    return Or(tuple(flat))


def at_most(n: int, var: str, sort: str, body: Formula) -> Formula:
    return Not(AtLeast(n + 1, var, sort, body))


def free_vars(f: Formula) -> FrozenSet[str]:
    if isinstance(f, (Top, Bot)):
        return frozenset()
    if isinstance(f, Atom):
        return (
            frozenset().union(*(term_vars(t) for t in f.args))
            if f.args
            else frozenset()
        )
    if isinstance(f, Eq):
        return term_vars(f.left) | term_vars(f.right)
    if isinstance(f, Adom):
        return term_vars(f.arg)
    if isinstance(f, Not):
        return free_vars(f.sub)
    if isinstance(f, (And, Or)):
        return (
            frozenset().union(*(free_vars(s) for s in f.subs))
            if f.subs
            else frozenset()
        )
    if isinstance(f, (Forall, Exists)):
        return free_vars(f.body) - {f.var}
    if isinstance(f, AtLeast):
        return free_vars(f.body) - {f.var}
    raise TypeError(f"unknown formula node {f!r}")


def relations_of(f: Formula) -> FrozenSet[str]:
    if isinstance(f, Atom):
        return frozenset({f.rel})
    if isinstance(f, (Top, Bot, Eq)):
        return frozenset()
    if isinstance(f, Adom):
        return frozenset()
    if isinstance(f, Not):
        return relations_of(f.sub)
    if isinstance(f, (And, Or)):
        return (
            frozenset().union(*(relations_of(s) for s in f.subs))
            if f.subs
            else frozenset()
        )
    if isinstance(f, (Forall, Exists, AtLeast)):
        return relations_of(f.body)
    raise TypeError(f"unknown formula node {f!r}")


def constants_of(f: Formula) -> FrozenSet[object]:

    def tc(t: Term) -> FrozenSet[object]:
        return frozenset({t.value}) if isinstance(t, Const) else frozenset()

    if isinstance(f, Atom):
        return frozenset().union(*(tc(t) for t in f.args)) if f.args else frozenset()
    if isinstance(f, Eq):
        return tc(f.left) | tc(f.right)
    if isinstance(f, Adom):
        return tc(f.arg)
    if isinstance(f, (Top, Bot)):
        return frozenset()
    if isinstance(f, Not):
        return constants_of(f.sub)
    if isinstance(f, (And, Or)):
        return (
            frozenset().union(*(constants_of(s) for s in f.subs))
            if f.subs
            else frozenset()
        )
    if isinstance(f, (Forall, Exists, AtLeast)):
        return constants_of(f.body)
    raise TypeError(f"unknown formula node {f!r}")


_counter = 0


def _fresh_name(base: str) -> str:
    global _counter
    _counter += 1
    return f"{base}__{_counter}"


def substitute(f: Formula, sub: Mapping[str, Term]) -> Formula:
    sub = {k: v for k, v in sub.items() if k in free_vars(f)}
    if not sub:
        return f

    def st(t: Term) -> Term:
        return sub.get(t.name, t) if isinstance(t, Var) else t

    if isinstance(f, Atom):
        return Atom(f.rel, tuple((st(t) for t in f.args)))
    if isinstance(f, Eq):
        return Eq(st(f.left), st(f.right))
    if isinstance(f, Adom):
        return Adom(f.sort, st(f.arg))
    if isinstance(f, (Top, Bot)):
        return f
    if isinstance(f, Not):
        return Not(substitute(f.sub, sub))
    if isinstance(f, And):
        return And(tuple((substitute(s, sub) for s in f.subs)))
    if isinstance(f, Or):
        return Or(tuple((substitute(s, sub) for s in f.subs)))
    if isinstance(f, (Forall, Exists, AtLeast)):
        incoming = (
            frozenset().union(*(term_vars(t) for t in sub.values()))
            if sub
            else frozenset()
        )
        var, body = (f.var, f.body)
        if var in incoming:
            new = _fresh_name(var)
            body = substitute(body, {var: Var(new)})
            var = new
        inner = substitute(body, {k: v for k, v in sub.items() if k != var})
        if isinstance(f, Forall):
            return Forall(var, f.sort, inner, f.rng)
        if isinstance(f, Exists):
            return Exists(var, f.sort, inner, f.rng)
        return AtLeast(f.n, var, f.sort, inner, f.rng)
    raise TypeError(f"unknown formula node {f!r}")


def size(f: Formula) -> int:
    if isinstance(f, (Top, Bot)):
        return 1
    if isinstance(f, Atom):
        return 1 + len(f.args)
    if isinstance(f, Eq):
        return 3
    if isinstance(f, Adom):
        return 2
    if isinstance(f, Not):
        return 1 + size(f.sub)
    if isinstance(f, (And, Or)):
        return 1 + sum((size(s) for s in f.subs))
    if isinstance(f, (Forall, Exists, AtLeast)):
        return 2 + size(f.body)
    raise TypeError(f"unknown formula node {f!r}")


def freshen(f: Formula) -> Formula:
    return _freshen(f, {})


def _freshen(f: Formula, env: Mapping[str, str]) -> Formula:

    def rt(t: Term) -> Term:
        if isinstance(t, Var) and t.name in env:
            return Var(env[t.name])
        return t

    if isinstance(f, (Top, Bot)):
        return f
    if isinstance(f, Atom):
        return Atom(f.rel, tuple((rt(t) for t in f.args)))
    if isinstance(f, Eq):
        return Eq(rt(f.left), rt(f.right))
    if isinstance(f, Adom):
        return Adom(f.sort, rt(f.arg))
    if isinstance(f, Not):
        return Not(_freshen(f.sub, env))
    if isinstance(f, And):
        return And(tuple((_freshen(s, env) for s in f.subs)))
    if isinstance(f, Or):
        return Or(tuple((_freshen(s, env) for s in f.subs)))
    if isinstance(f, (Forall, Exists, AtLeast)):
        new = _fresh_name(f.var)
        e2 = dict(env)
        e2[f.var] = new
        body = _freshen(f.body, e2)
        if isinstance(f, Forall):
            return Forall(new, f.sort, body, f.rng)
        if isinstance(f, Exists):
            return Exists(new, f.sort, body, f.rng)
        return AtLeast(f.n, new, f.sort, body, f.rng)
    raise TypeError(f"unknown formula node {f!r}")
