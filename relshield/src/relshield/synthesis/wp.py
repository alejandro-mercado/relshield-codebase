"""Construct weakest preconditions for relational tool transitions."""

from __future__ import annotations
from typing import Dict, Iterable, List, Mapping, Optional, Sequence, Tuple
from ..logic.evaluate import EvalDomain, holds
from ..logic.formula import (
    ADOM_RANGE,
    EXT_RANGE,
    FRESH_RANGE,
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
    conj,
    disj,
    free_vars,
    freshen,
    implies,
    substitute,
)
from ..logic.instance import GENERIC, RIGID, Instance, Schema, Value
from ..spec.domain import Assign, Branch, Domain, ToolSpec

_uid = 0


def _fresh(base: str) -> str:
    global _uid
    _uid += 1
    return f"{base}${_uid}"


def post_adom(
    schema: Schema,
    resolved: Mapping[str, Assign],
    sort: str,
    fresh: Sequence[Tuple[str, str]] = (),
) -> Formula:
    from ..logic.relativise import occurs

    z = Var("__z")
    parts: List[Formula] = []
    for rel, sig in schema.relations.items():
        a = resolved[rel]
        for pos, s in enumerate(sig):
            if s != sort:
                continue
            names = [_fresh(f"y{pos}_{i}") for i in range(len(sig))]
            sub: Dict[str, Term] = {}
            for i, (p, nm) in enumerate(zip(a.params, names)):
                sub[p] = z if i == pos else Var(nm)
            body = substitute(a.body, sub)
            for i, (nm, si) in enumerate(zip(names, sig)):
                if i == pos:
                    continue
                if schema.sorts[si].kind == GENERIC:
                    dom = disj(
                        occurs(schema, si, nm),
                        *[Eq(Var(nm), Var(fv)) for fv, fs in fresh if fs == si],
                    )
                    body = Exists(nm, si, conj(dom, body), EXT_RANGE)
                else:
                    body = Exists(nm, si, body)
            parts.append(body)
    return disj(*parts) if parts else Bot()


def not_in_adom(schema: Schema, sort: str, var: str) -> Formula:
    z = Var(var)
    parts: List[Formula] = []
    for rel, sig in schema.relations.items():
        for pos, s in enumerate(sig):
            if s != sort:
                continue
            names = [_fresh(f"w{pos}_{i}") for i in range(len(sig))]
            args: List[Term] = [
                z if i == pos else Var(nm) for i, nm in enumerate(names)
            ]
            body: Formula = Atom(rel, tuple(args))
            for i, (nm, si) in enumerate(zip(names, sig)):
                if i == pos:
                    continue
                body = Exists(nm, si, body)
            parts.append(body)
    return Not(disj(*parts)) if parts else Top()


def after(
    schema: Schema,
    resolved: Mapping[str, Assign],
    X: Formula,
    stable_sorts: Optional[Sequence[str]] = None,
    fresh: Sequence[Tuple[str, str]] = (),
) -> Formula:
    stable = set(stable_sorts or ())
    if isinstance(X, Adom):
        raise TypeError(
            "wp.after received an Adom node: the compact active-domain representation is lowering-only and must not be substituted through a branch.  Expand it first (relshield.synthesis.adom.expand)."
        )
    if isinstance(X, (Top, Bot, Eq)):
        return X
    if isinstance(X, Atom):
        a = resolved[X.rel]
        return substitute(a.body, {p: t for p, t in zip(a.params, X.args)})
    if isinstance(X, Not):
        return Not(after(schema, resolved, X.sub, stable_sorts, fresh))
    if isinstance(X, And):
        return And(
            tuple((after(schema, resolved, s, stable_sorts, fresh) for s in X.subs))
        )
    if isinstance(X, Or):
        return Or(
            tuple((after(schema, resolved, s, stable_sorts, fresh) for s in X.subs))
        )
    if isinstance(X, (Forall, Exists, AtLeast)):
        inner = after(schema, resolved, X.body, stable_sorts, fresh)
        if schema.sorts[X.sort].kind == RIGID:
            if isinstance(X, Forall):
                return Forall(X.var, X.sort, inner, X.rng)
            if isinstance(X, Exists):
                return Exists(X.var, X.sort, inner, X.rng)
            return AtLeast(X.n, X.var, X.sort, inner, X.rng)
        if X.rng != ADOM_RANGE:
            if isinstance(X, Forall):
                return Forall(X.var, X.sort, inner, X.rng)
            if isinstance(X, Exists):
                return Exists(X.var, X.sort, inner, X.rng)
            return AtLeast(X.n, X.var, X.sort, inner, X.rng)
        if X.sort in stable:
            guard = pre_adom(schema, X.sort, X.var)
        else:
            guard = substitute(
                post_adom(schema, resolved, X.sort, fresh), {"__z": Var(X.var)}
            )
        if isinstance(X, Forall):
            return Forall(X.var, X.sort, implies(guard, inner), EXT_RANGE)
        if isinstance(X, Exists):
            return Exists(X.var, X.sort, conj(guard, inner), EXT_RANGE)
        return AtLeast(X.n, X.var, X.sort, conj(guard, inner), EXT_RANGE)
    raise TypeError(f"unknown formula node {X!r}")


def pre_adom(schema: Schema, sort: str, var: str = "__z") -> Formula:
    return Not(not_in_adom(schema, sort, var))


_STABLE_CACHE: Dict[int, Tuple["Branch", Schema, Tuple[str, ...]]] = {}


def stable_sorts_of(
    domain: Domain, branch: "Branch", timeout_ms: int = 8000
) -> Tuple[str, ...]:
    schema = domain.schema
    key = id(branch)
    hit = _STABLE_CACHE.get(key)
    if hit is not None and hit[0] is branch and (hit[1] is schema):
        return hit[2]
    from . import smt

    resolved = branch.resolved_assign(schema)
    closure: List[Tuple[str, str, Optional[Formula]]] = []
    for v, s in branch.fresh:
        closure.append((v, s, not_in_adom(schema, s, v)))
    for v, s in branch.choose:
        closure.append((v, s, pre_adom(schema, s, v)))
    out: List[str] = []
    for name, sort in schema.sorts.items():
        if sort.kind != GENERIC:
            continue
        post = post_adom(schema, resolved, name, branch.fresh)
        pre = pre_adom(schema, name, "__z")
        r = smt.adom_unchanged_for_sort(
            schema, name, pre, post, "__z", closure, timeout_ms
        )
        if r.proved:
            out.append(name)
    _STABLE_CACHE[key] = (branch, schema, tuple(out))
    return tuple(out)


def is_identity_branch(schema: Schema, branch: Branch) -> bool:
    if branch.fresh or branch.choose:
        return False
    resolved = branch.resolved_assign(schema)
    for rel, sig in schema.relations.items():
        if resolved[rel] != Assign.frame(rel, len(sig)):
            return False
    return True


def identity_branches_of(domain: Domain) -> Tuple[Tuple[str, str], ...]:
    out: List[Tuple[str, str]] = []
    for t in domain.controllable_tools:
        for b in t.branches:
            if is_identity_branch(domain.schema, b):
                out.append((t.name, b.name))
    return tuple(out)


def wp_branch(
    domain: Domain,
    branch: Branch,
    X: Formula,
    optimise: bool = True,
    identity_fast_path: bool = False,
) -> Formula:
    schema = domain.schema
    if identity_fast_path and is_identity_branch(schema, branch):
        return implies(branch.pre, freshen(X))
    resolved = branch.resolved_assign(schema)
    stable = stable_sorts_of(domain, branch) if optimise else ()
    body = after(schema, resolved, freshen(X), stable, branch.fresh)
    if branch.fresh:
        distinct: List[Formula] = []
        seen: List[Tuple[str, str]] = []
        for v, s in branch.fresh:
            for v2, s2 in seen:
                if s2 == s:
                    distinct.append(Not(Eq(Var(v), Var(v2))))
            seen.append((v, s))
        guards = [not_in_adom(schema, s, v) for v, s in branch.fresh]
        body = implies(conj(*guards, *distinct), body)
        for v, s in reversed(branch.fresh):
            body = Forall(v, s, body, FRESH_RANGE)
    if branch.choose:
        guards = [
            pre_adom(schema, s, v)
            for v, s in branch.choose
            if schema.sorts[s].kind == GENERIC
        ]
        body = implies(conj(branch.choose_cond, *guards), body)
        for v, s in reversed(branch.choose):
            body = Forall(v, s, body)
    return implies(branch.pre, body)


def wp(
    domain: Domain,
    tool: ToolSpec,
    X: Formula,
    optimise: bool = True,
    identity_fast_path: bool = False,
) -> Formula:
    return conj(
        *(wp_branch(domain, b, X, optimise, identity_fast_path) for b in tool.branches)
    )


def guard_formula(
    domain: Domain, tool: ToolSpec, X: Formula, identity_fast_path: bool = False
) -> Formula:
    return conj(tool.guard, wp(domain, tool, X, identity_fast_path=identity_fast_path))


def some_call_keeps(
    domain: Domain, X: Formula, tools: Optional[Sequence[ToolSpec]] = None,
    identity_fast_path: bool = False,
) -> Formula:
    schema = domain.schema
    parts: List[Formula] = []
    for t in domain.controllable_tools if tools is None else tools:
        f = guard_formula(domain, t, X, identity_fast_path=identity_fast_path)
        for p, s in reversed(t.params):
            if schema.sorts[s].kind == GENERIC:
                f = Exists(p, s, conj(pre_adom(schema, s, p), f))
            else:
                f = Exists(p, s, f)
        parts.append(f)
    return disj(*parts)


def forall_active(schema: Schema, var: str, sort: str, body: Formula) -> Formula:
    if schema.sorts[sort].kind == GENERIC:
        return Forall(var, sort, implies(pre_adom(schema, sort, var), body))
    return Forall(var, sort, body)


def no_controllable_call_enabled(
    domain: Domain, tools: Optional[Sequence[ToolSpec]] = None
) -> Formula:
    schema = domain.schema
    parts: List[Formula] = []
    for t in domain.controllable_tools if tools is None else tools:
        f: Formula = Not(t.guard)
        for p, s in reversed(t.params):
            f = forall_active(schema, p, s, f)
        parts.append(f)
    return conj(*parts)


def all_calls_keep(
    domain: Domain, X: Formula, tools: Optional[Sequence[ToolSpec]] = None,
    identity_fast_path: bool = False,
) -> Formula:
    parts: List[Formula] = []
    for t in domain.tools if tools is None else tools:
        f = implies(t.guard, wp(domain, t, X, identity_fast_path=identity_fast_path))
        for p, s in reversed(t.params):
            f = forall_active(domain.schema, p, s, f)
        parts.append(f)
    return conj(*parts)


def F(domain: Domain, psi: Formula, X: Formula, identity_fast_path: bool = False) -> Formula:
    parts: List[Formula] = [
        psi,
        disj(no_controllable_call_enabled(domain), some_call_keeps(domain, X, identity_fast_path=identity_fast_path)),
    ]
    uncontrollable = domain.uncontrollable_tools
    if uncontrollable:
        parts.append(all_calls_keep(domain, X, tools=uncontrollable, identity_fast_path=identity_fast_path))
    return conj(*parts)


def fresh_nesting(f: Formula) -> Dict[str, int]:
    hit = _NESTING_CACHE.get(id(f))
    if hit is not None and hit[0] is f:
        return hit[1]
    out = _fresh_nesting(f)
    _NESTING_CACHE[id(f)] = (f, out)
    return out


_NESTING_CACHE: Dict[int, Tuple[Formula, Dict[str, int]]] = {}


def _fresh_nesting(f: Formula) -> Dict[str, int]:
    if isinstance(f, (Top, Bot, Atom, Eq, Adom)):
        return {}
    if isinstance(f, Not):
        return _fresh_nesting(f.sub)
    if isinstance(f, (And, Or)):
        out: Dict[str, int] = {}
        for sub in f.subs:
            for k, v in _fresh_nesting(sub).items():
                out[k] = max(out.get(k, 0), v)
        return out
    if isinstance(f, (Forall, Exists, AtLeast)):
        out = dict(_fresh_nesting(f.body))
        if f.rng == FRESH_RANGE:
            out[f.sort] = out.get(f.sort, 0) + 1
        return out
    raise TypeError(f"unknown formula node {f!r}")


def env_closed(
    domain: Domain,
    psi: Formula,
    assume: Sequence[Formula] = (),
    timeout_ms: int = 10000,
):
    from . import smt

    tools = domain.uncontrollable_tools
    if not tools:
        return None
    return smt.implies_valid(
        domain.schema,
        conj(psi, *assume),
        all_calls_keep(domain, psi, tools=tools),
        timeout_ms,
    )


def fresh_placeholders(
    domain: Domain,
    inst: Instance,
    extra_used: Iterable[Value] = (),
    formula: Optional[Formula] = None,
) -> Dict[str, List[Value]]:
    used = set(inst.adom_all()) | set(domain.schema.rigid_values) | set(extra_used)
    need = dict(domain.max_fresh())
    if formula is not None:
        for srt, n in fresh_nesting(formula).items():
            need[srt] = max(need.get(srt, 0), n)
    out: Dict[str, List[Value]] = {}
    for s, sort in domain.schema.sorts.items():
        if sort.kind != GENERIC:
            continue
        k = max(need.get(s, 0), 1)
        vals: List[Value] = []
        i = 0
        while len(vals) < k:
            v = f"~{s}{i}"
            if v not in used:
                vals.append(v)
            i += 1
        out[s] = vals
    return out


def eval_domain_for_wp(
    domain: Domain,
    inst: Instance,
    extra_used: Iterable[Value] = (),
    formula: Optional[Formula] = None,
) -> EvalDomain:
    return EvalDomain(inst, fresh_placeholders(domain, inst, extra_used, formula))


def eval_wp(
    domain: Domain,
    inst: Instance,
    f: Formula,
    env: Optional[Mapping[str, Value]] = None,
) -> bool:
    return holds(
        inst,
        f,
        env or {},
        dom=eval_domain_for_wp(domain, inst, (env or {}).values(), f),
    )
