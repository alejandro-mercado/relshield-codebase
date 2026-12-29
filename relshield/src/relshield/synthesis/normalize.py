"""Provide normalize operations for relational shield synthesis."""

from __future__ import annotations
import time
from dataclasses import dataclass, field
from typing import Dict, List, Mapping, Optional, Sequence, Set, Tuple
from ..logic.formula import (
    ADOM_RANGE,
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
    size,
)
from ..logic.instance import GENERIC, RIGID, Schema
from ..logic.simplify import alpha_key

BY_CONSTRUCTION = "BY_CONSTRUCTION"
CERTIFIED = "CERTIFIED"
UNCERTIFIED = "UNCERTIFIED"
RULES: Dict[str, Tuple[str, str]] = {
    "A1_not_not": ("A", "NOT NOT X == X"),
    "A2_not_top": ("A", "NOT Top == Bot"),
    "A3_not_bot": ("A", "NOT Bot == Top"),
    "A4_flatten_and": ("A", "AND is associative"),
    "A5_flatten_or": ("A", "OR is associative"),
    "A6_and_unit": ("A", "Top is the unit of AND; AND() == Top; AND(X) == X"),
    "A7_and_zero": ("A", "Bot is the zero of AND"),
    "A8_or_unit": ("A", "Bot is the unit of OR; OR() == Bot; OR(X) == X"),
    "A9_or_zero": ("A", "Top is the zero of OR"),
    "A10_dedup_and": ("A", "AND is idempotent (up to alpha-equivalence)"),
    "A11_dedup_or": ("A", "OR is idempotent (up to alpha-equivalence)"),
    "A12_eq_fold": ("A", "c1=c2 folds on rigid constants; x=x == Top"),
    "A13_vacuous_q": (
        "A",
        "Q x:S. B == B when x is not free in B AND sort S is provably non-empty (RIGID with a declared value set)",
    ),
    "A14_quant_fold": (
        "A",
        "Forall x. Top == Top; Exists/AtLeast x. Bot == Bot; AtLeast n<=0 == Top",
    ),
    "B1_literal": (
        "B",
        "drop a conjunct that already occurs verbatim (alpha) in the context",
    ),
    "B2_structural": (
        "B",
        "drop a conjunct whose entailment has a mechanically constructed witness (active-domain witness from a context atom; disjunct subsumption)",
    ),
    "B3_solver": (
        "B",
        "drop a conjunct the SMT path PROVES the context entails, asked pointwise with every free variable explicitly closed",
    ),
}


@dataclass(frozen=True)
class Budget:
    max_queries: int = 200
    smt_timeout_ms: int = 1500
    pass_b_max_nodes: int = 60000
    use_solver: bool = True
    max_ab_iters: int = 4
    max_log: int = 2000


DEFAULT_BUDGET = Budget()
NO_SOLVER_BUDGET = Budget(use_solver=False)


@dataclass(frozen=True)
class NormStep:
    rule: str
    provenance: str
    path: str
    removed: int
    detail: str = ""

    def line(self) -> str:
        return f"{self.rule:18s} {self.provenance:15s} -{self.removed:<6d} @{self.path}  {self.detail}"


@dataclass
class NormResult:
    emitted: Formula
    after_a: Formula
    final: Formula
    emitted_size: int
    after_a_size: int
    final_size: int
    log: List[NormStep] = field(default_factory=list)
    counters: Dict[str, int] = field(default_factory=dict)
    removed_by_rule: Dict[str, int] = field(default_factory=dict)
    smt_queries: int = 0
    smt_proved: int = 0
    smt_unknown: int = 0
    smt_counterexample: int = 0
    smt_seconds: float = 0.0
    declined: int = 0
    adom_nodes: int = 0
    notes: List[str] = field(default_factory=list)
    pre_block: int = 0

    @property
    def removed_by_construction(self) -> int:
        return sum(
            (
                n
                for r, n in self.removed_by_rule.items()
                if RULES.get(r, ("A", ""))[0] == "A"
                or r in ("B1_literal", "B2_structural")
            )
        )

    @property
    def removed_certified(self) -> int:
        return self.removed_by_rule.get("B3_solver", 0)

    def summary(self) -> str:
        out = [
            f"emitted {self.emitted_size} -> passA {self.after_a_size} -> passA+B {self.final_size}"
        ]
        for r in sorted(self.counters):
            out.append(
                f"   {r:18s} fired {self.counters[r]:5d}   nodes removed {self.removed_by_rule.get(r, 0)}"
            )
        out.append(
            f"   SMT: {self.smt_queries} queries ({self.smt_proved} PROVED / {self.smt_counterexample} COUNTEREXAMPLE / {self.smt_unknown} not-proved), {self.smt_seconds:.1f}s; {self.declined} conjunct(s) KEPT for want of a justification"
        )
        return "\n".join(out)


_AK: Dict[int, Tuple[Formula, str]] = {}
_AK_CAP = 400000


def _ak(f: Formula) -> str:
    hit = _AK.get(id(f))
    if hit is not None and hit[0] is f:
        return hit[1]
    if len(_AK) > _AK_CAP:
        _AK.clear()
    k = alpha_key(f)
    _AK[id(f)] = (f, k)
    return k


class _PassA:

    def __init__(
        self,
        schema: Schema,
        log: List[NormStep],
        counters: Dict[str, int],
        removed: Dict[str, int],
        max_log: int = 2000,
    ) -> None:
        self.schema = schema
        self.log = log
        self.counters = counters
        self.removed = removed
        self.max_log = max_log

    def fire(self, rule: str, path: str, removed: int, detail: str = "") -> None:
        self.counters[rule] = self.counters.get(rule, 0) + 1
        self.removed[rule] = self.removed.get(rule, 0) + max(0, removed)
        if len(self.log) < self.max_log:
            self.log.append(
                NormStep(rule, BY_CONSTRUCTION, path, max(0, removed), detail)
            )

    def nonempty_sort(self, sort: str) -> bool:
        s = self.schema.sorts.get(sort)
        return bool(s is not None and s.kind == RIGID and (len(s.values) > 0))

    def run(self, f: Formula, path: str = "") -> Formula:
        if isinstance(f, (Top, Bot, Atom, Adom)):
            return f
        if isinstance(f, Eq):
            return self._eq(f, path)
        if isinstance(f, Not):
            s = self.run(f.sub, path + ".0" if path else "0")
            if isinstance(s, Not):
                self.fire("A1_not_not", path, 2)
                return s.sub
            if isinstance(s, Top):
                self.fire("A2_not_top", path, 1)
                return Bot()
            if isinstance(s, Bot):
                self.fire("A3_not_bot", path, 1)
                return Top()
            return f if s is f.sub else Not(s)
        if isinstance(f, (And, Or)):
            return self._junction(f, path)
        if isinstance(f, (Forall, Exists, AtLeast)):
            return self._binder(f, path)
        raise TypeError(f"unknown formula node {f!r}")

    def _eq(self, f: Eq, path: str) -> Formula:
        if isinstance(f.left, Const) and isinstance(f.right, Const):
            out: Formula = Top() if f.left.value == f.right.value else Bot()
            self.fire("A12_eq_fold", path, size(f) - 1, f"{f.left} = {f.right}")
            return out
        if (
            isinstance(f.left, Var)
            and isinstance(f.right, Var)
            and (f.left.name == f.right.name)
        ):
            self.fire("A12_eq_fold", path, size(f) - 1, f"{f.left} = {f.right}")
            return Top()
        return f

    def _junction(self, f, path: str) -> Formula:
        is_and = isinstance(f, And)
        unit, zero = (Top, Bot) if is_and else (Bot, Top)
        flat_rule = "A4_flatten_and" if is_and else "A5_flatten_or"
        unit_rule = "A6_and_unit" if is_and else "A8_or_unit"
        zero_rule = "A7_and_zero" if is_and else "A9_or_zero"
        dedup_rule = "A10_dedup_and" if is_and else "A11_dedup_or"
        out: List[Formula] = []
        seen: Set[str] = set()
        for i, raw in enumerate(f.subs):
            s = self.run(raw, f"{path}.{i}" if path else str(i))
            queue = [s]
            if isinstance(s, type(f)):
                self.fire(flat_rule, path, 1, f"child {i}")
                queue = list(s.subs)
            for x in queue:
                if isinstance(x, unit):
                    self.fire(unit_rule, path, 1)
                    continue
                if isinstance(x, zero):
                    dropped = sum((size(y) for y in out)) + sum(
                        (size(y) for y in f.subs[i + 1 :])
                    )
                    self.fire(zero_rule, path, dropped, "absorbing element")
                    return zero()
                k = _ak(x)
                if k in seen:
                    self.fire(dedup_rule, path, size(x), "duplicate operand")
                    continue
                seen.add(k)
                out.append(x)
        if not out:
            self.fire(unit_rule, path, 0, "empty junction")
            return unit()
        if len(out) == 1:
            self.fire(unit_rule, path, 1, "singleton junction")
            return out[0]
        unchanged = len(out) == len(f.subs) and all(
            (a is b for a, b in zip(out, f.subs))
        )
        return f if unchanged else And(tuple(out)) if is_and else Or(tuple(out))

    def _binder(self, f, path: str) -> Formula:
        b = self.run(f.body, f"{path}.0" if path else "0")
        if isinstance(f, AtLeast) and f.n <= 0:
            self.fire("A14_quant_fold", path, size(f) - 1, "AtLeast n<=0")
            return Top()
        if isinstance(f, Forall) and isinstance(b, Top):
            self.fire("A14_quant_fold", path, size(f) - 1, "Forall x. Top")
            return Top()
        if isinstance(f, (Exists, AtLeast)) and isinstance(b, Bot):
            self.fire("A14_quant_fold", path, size(f) - 1, "Exists/AtLeast x. Bot")
            return Bot()
        if f.var not in free_vars(b):
            if self.nonempty_sort(f.sort):
                self.fire(
                    "A13_vacuous_q", path, 2, f"{f.var}:{f.sort} unused, sort non-empty"
                )
                return b
        if b is f.body:
            return f
        if isinstance(f, Forall):
            return Forall(f.var, f.sort, b, f.rng)
        if isinstance(f, Exists):
            return Exists(f.var, f.sort, b, f.rng)
        return AtLeast(f.n, f.var, f.sort, b, f.rng)


def pass_a(
    f: Formula,
    schema: Schema,
    log: Optional[List[NormStep]] = None,
    counters: Optional[Dict[str, int]] = None,
    removed: Optional[Dict[str, int]] = None,
    max_iters: int = 12,
    max_log: int = 2000,
) -> Formula:
    log = log if log is not None else []
    counters = counters if counters is not None else {}
    removed = removed if removed is not None else {}
    p = _PassA(schema, log, counters, removed, max_log=max_log)
    cur = f
    for _ in range(max_iters):
        nxt = p.run(cur)
        if _ak(nxt) == _ak(cur):
            return nxt
        cur = nxt
    return cur


def _positive_conjuncts(f: Formula) -> List[Formula]:
    if isinstance(f, And):
        out: List[Formula] = []
        for s in f.subs:
            out.extend(_positive_conjuncts(s))
        return out
    return [f]


def _witness_positions(f: Formula, out: Set[Tuple[str, str]], schema: Schema) -> None:
    if isinstance(f, Adom):
        if isinstance(f.arg, Var):
            out.add((f.arg.name, f.sort))
        return
    if isinstance(f, Atom):
        sig = schema.relations.get(f.rel)
        if sig is None:
            return
        for pos, t in enumerate(f.args):
            if isinstance(t, Var):
                out.add((t.name, sig[pos]))
        return
    if isinstance(f, And):
        for s in f.subs:
            _witness_positions(s, out, schema)
        return
    if isinstance(f, Exists) or (isinstance(f, AtLeast) and f.n >= 1):
        inner: Set[Tuple[str, str]] = set()
        _witness_positions(f.body, inner, schema)
        out.update({(v, s) for v, s in inner if v != f.var})
        return
    if isinstance(f, Or) and f.subs:
        sets = []
        for s in f.subs:
            cur: Set[Tuple[str, str]] = set()
            _witness_positions(s, cur, schema)
            sets.append(cur)
        common = set(sets[0])
        for s in sets[1:]:
            common &= s
        out.update(common)
        return
    return


class _AdomShapes:

    def __init__(self, schema: Schema) -> None:
        self.schema = schema
        self._cache: Dict[Tuple[str, str], str] = {}

    def key(self, sort: str, var: str) -> str:
        hit = self._cache.get((sort, var))
        if hit is None:
            from .wp import pre_adom

            hit = _ak(pass_a(pre_adom(self.schema, sort, var), self.schema))
            self._cache[sort, var] = hit
        return hit

    def match(self, f: Formula) -> Optional[Tuple[str, str]]:
        if isinstance(f, Adom):
            return (f.arg.name, f.sort) if isinstance(f.arg, Var) else None
        fv = free_vars(f)
        if len(fv) != 1:
            return None
        v = next(iter(fv))
        k = _ak(f)
        for sort, s in self.schema.sorts.items():
            if s.kind != GENERIC:
                continue
            if self.key(sort, v) == k:
                return (v, sort)
        return None


def _disjuncts(f: Formula) -> List[Formula]:
    return list(f.subs) if isinstance(f, Or) else [f]


def _implies(a: Formula, b: Formula) -> Formula:
    if isinstance(a, Top):
        return b
    return Or((Not(a), b))


class _PassB:

    def __init__(
        self, schema: Schema, senv: Mapping[str, str], res: NormResult, budget: Budget
    ) -> None:
        self.schema = schema
        self.base_senv = dict(senv)
        self.res = res
        self.budget = budget
        self.shapes = _AdomShapes(schema)
        self._qcache: Dict[Tuple[str, str], str] = {}
        self.protected: Set[int] = set()

    def fire(self, rule: str, prov: str, path: str, removed: int, detail: str) -> None:
        self.res.counters[rule] = self.res.counters.get(rule, 0) + 1
        self.res.removed_by_rule[rule] = self.res.removed_by_rule.get(rule, 0) + max(
            0, removed
        )
        if len(self.res.log) < self.budget.max_log:
            self.res.log.append(NormStep(rule, prov, path, max(0, removed), detail))

    def entails(
        self, ctx: Sequence[Formula], target: Formula, senv: Mapping[str, str]
    ) -> Tuple[Optional[str], str, str]:
        if not ctx:
            ctx_conj: Formula = Top()
        else:
            ctx_conj = And(tuple(ctx)) if len(ctx) > 1 else ctx[0]
        flat: List[Formula] = []
        for c in ctx:
            flat.extend(_positive_conjuncts(c))
        tkey = _ak(target)
        for c in flat:
            if _ak(c) == tkey:
                return (
                    "B1_literal",
                    BY_CONSTRUCTION,
                    "identical (alpha) formula in context",
                )
        hit = self.shapes.match(target)
        if hit is not None:
            v, sort = hit
            wit: Set[Tuple[str, str]] = set()
            for c in flat:
                _witness_positions(c, wit, self.schema)
            if (v, sort) in wit:
                src = None
                for c in flat:
                    one: Set[Tuple[str, str]] = set()
                    _witness_positions(c, one, self.schema)
                    if (v, sort) in one:
                        src = c
                        break
                return (
                    "B2_structural",
                    BY_CONSTRUCTION,
                    f"adom-witness: {v}:{sort} occurs positively in {str(src)[:90]}",
                )
        if isinstance(target, Or):
            tds = {_ak(d) for d in _disjuncts(target)}
            for c in flat:
                cds = _disjuncts(c)
                if cds and all((_ak(d) in tds for d in cds)):
                    return (
                        "B2_structural",
                        BY_CONSTRUCTION,
                        f"disjunct subsumption: every disjunct of a context formula ({len(cds)}) occurs among the target's ({len(tds)})",
                    )
        if not self.budget.use_solver:
            return (None, UNCERTIFIED, "solver disabled by budget")
        if self.res.smt_queries >= self.budget.max_queries:
            return (None, UNCERTIFIED, "solver query budget exhausted")
        closed = self._close(_implies(ctx_conj, target), senv)
        if closed is None:
            return (
                None,
                UNCERTIFIED,
                "free variable of unknown sort; cannot close the query pointwise, so it is not asked",
            )
        key = (_ak(ctx_conj), tkey)
        cached = self._qcache.get(key)
        if cached is None:
            from . import smt

            t0 = time.time()
            r = smt.implies_valid(
                self.schema, Top(), closed, timeout_ms=self.budget.smt_timeout_ms
            )
            self.res.smt_seconds += time.time() - t0
            self.res.smt_queries += 1
            cached = r.status
            self._qcache[key] = cached
            if cached == "PROVED":
                self.res.smt_proved += 1
            elif cached == "COUNTEREXAMPLE":
                self.res.smt_counterexample += 1
            else:
                self.res.smt_unknown += 1
        if cached == "PROVED":
            return (
                "B3_solver",
                CERTIFIED,
                "SMT: context |= conjunct, PROVED pointwise over every structure",
            )
        return (None, UNCERTIFIED, f"SMT: {cached} -- KEEP")

    def _close(self, f: Formula, senv: Mapping[str, str]) -> Optional[Formula]:
        out = f
        for v in sorted(free_vars(f)):
            s = senv.get(v) or self.base_senv.get(v)
            if s is None:
                return None
            out = Forall(v, s, out, ADOM_RANGE)
        return out

    def run(
        self,
        f: Formula,
        ctx: Tuple[Formula, ...],
        senv: Dict[str, str],
        path: str = "",
        top: bool = False,
    ) -> Formula:
        if isinstance(f, (Top, Bot, Atom, Eq, Adom)):
            return f
        if isinstance(f, Not):
            s = self.run(f.sub, ctx, senv, f"{path}.0" if path else "0")
            return f if s is f.sub else Not(s)
        if isinstance(f, And):
            return self._and(f, ctx, senv, path, top)
        if isinstance(f, Or):
            return self._or(f, ctx, senv, path)
        if isinstance(f, (Forall, Exists, AtLeast)):
            ctx2 = tuple((c for c in ctx if f.var not in free_vars(c)))
            s2 = dict(senv)
            s2[f.var] = f.sort
            b = self.run(f.body, ctx2, s2, f"{path}.0" if path else "0")
            if b is f.body:
                return f
            if isinstance(f, Forall):
                return Forall(f.var, f.sort, b, f.rng)
            if isinstance(f, Exists):
                return Exists(f.var, f.sort, b, f.rng)
            return AtLeast(f.n, f.var, f.sort, b, f.rng)
        raise TypeError(f"unknown formula node {f!r}")

    def _and(
        self,
        f: And,
        ctx: Tuple[Formula, ...],
        senv: Dict[str, str],
        path: str,
        top: bool,
    ) -> Formula:
        kept: List[Formula] = []
        for i, sub in enumerate(f.subs):
            p = f"{path}.{i}" if path else str(i)
            local = ctx + tuple(f.subs[:i])
            if not (top and i in self.protected):
                rule, prov, detail = self.entails(local, sub, senv)
                if rule is not None:
                    self.fire(rule, prov, p, size(sub), f"conjunct dropped -- {detail}")
                    continue
                self.res.declined += 1
            kept.append(self.run(sub, local, senv, p))
        if not kept:
            self.fire(
                "A6_and_unit", BY_CONSTRUCTION, path, 1, "junction emptied by PASS B"
            )
            return Top()
        if len(kept) == 1:
            if len(f.subs) > 1:
                self.fire(
                    "A6_and_unit",
                    BY_CONSTRUCTION,
                    path,
                    1,
                    "singleton junction after PASS B",
                )
            return kept[0]
        unchanged = len(kept) == len(f.subs) and all(
            (a is b for a, b in zip(kept, f.subs))
        )
        return f if unchanged else And(tuple(kept))

    def _or(
        self, f: Or, ctx: Tuple[Formula, ...], senv: Dict[str, str], path: str
    ) -> Formula:
        kept: List[Formula] = []
        for i, sub in enumerate(f.subs):
            p = f"{path}.{i}" if path else str(i)
            local = ctx + tuple((Not(d) for d in f.subs[:i]))
            rule, prov, detail = self.entails(local, Not(sub), senv)
            if rule is not None:
                self.fire(
                    rule,
                    prov,
                    p,
                    size(sub),
                    f"disjunct dropped (context |= ~D) -- {detail}",
                )
                continue
            self.res.declined += 1
            kept.append(self.run(sub, local, senv, p))
        if not kept:
            self.fire(
                "A8_or_unit", BY_CONSTRUCTION, path, 1, "junction emptied by PASS B"
            )
            return Bot()
        if len(kept) == 1:
            if len(f.subs) > 1:
                self.fire(
                    "A8_or_unit",
                    BY_CONSTRUCTION,
                    path,
                    1,
                    "singleton junction after PASS B",
                )
            return kept[0]
        unchanged = len(kept) == len(f.subs) and all(
            (a is b for a, b in zip(kept, f.subs))
        )
        return f if unchanged else Or(tuple(kept))


def infer_sorts(f: Formula, schema: Schema) -> Dict[str, str]:
    out: Dict[str, str] = {}

    def go(g: Formula) -> None:
        if isinstance(g, Atom):
            sig = schema.relations.get(g.rel)
            if sig:
                for pos, t in enumerate(g.args):
                    if isinstance(t, Var):
                        out.setdefault(t.name, sig[pos])
            return
        if isinstance(g, Adom):
            if isinstance(g.arg, Var):
                out.setdefault(g.arg.name, g.sort)
            return
        if isinstance(g, (Top, Bot, Eq)):
            return
        if isinstance(g, Not):
            go(g.sub)
            return
        if isinstance(g, (And, Or)):
            for s in g.subs:
                go(s)
            return
        if isinstance(g, (Forall, Exists, AtLeast)):
            go(g.body)
            return
        return

    go(f)
    return out


def normalize_guard(
    domain,
    tool,
    guard: Formula,
    budget: Budget = DEFAULT_BUDGET,
    compact_adom: bool = False,
) -> NormResult:
    schema = domain.schema
    res = NormResult(
        emitted=guard,
        after_a=guard,
        final=guard,
        emitted_size=size(guard),
        after_a_size=size(guard),
        final_size=size(guard),
    )
    senv: Dict[str, str] = {p: s for p, s in getattr(tool, "params", ())}
    inferred = infer_sorts(guard, schema)
    for v, s in inferred.items():
        senv.setdefault(v, s)
    a = pass_a(
        guard,
        schema,
        res.log,
        res.counters,
        res.removed_by_rule,
        max_log=budget.max_log,
    )
    if compact_adom:
        from .adom import compact, count as adom_count

        before = size(a)
        a = compact(schema, a)
        if size(a) != before:
            res.counters["ADOM_compact"] = res.counters.get("ADOM_compact", 0) + 1
            res.removed_by_rule["ADOM_compact"] = res.removed_by_rule.get(
                "ADOM_compact", 0
            ) + (before - size(a))
            a = pass_a(
                a,
                schema,
                res.log,
                res.counters,
                res.removed_by_rule,
                max_log=budget.max_log,
            )
        res.adom_nodes = adom_count(a)
    res.after_a = a
    res.after_a_size = size(a)
    res.final, res.final_size = (a, res.after_a_size)
    missing = sorted(free_vars(a) - set(senv))
    if missing:
        res.notes.append(
            f"free variables of unknown sort; every solver query mentioning them is declined (conjunct kept): {missing}"
        )
    if res.after_a_size > budget.pass_b_max_nodes:
        res.notes.append(
            f"PASS B not run: {res.after_a_size} nodes is above the {budget.pass_b_max_nodes}-node budget, so every residual conjunct is UNCERTIFIED and KEPT"
        )
        return res
    pre_a = pass_a(getattr(tool, "guard", Top()), schema, max_log=0)
    if compact_adom:
        from .adom import compact

        pre_a = pass_a(compact(schema, pre_a), schema, max_log=0)
    pre_parts = {_ak(c) for c in _positive_conjuncts(pre_a)} - {_ak(Top())}
    b = _PassB(schema, senv, res, budget)
    if isinstance(a, And):
        b.protected = {i for i, s in enumerate(a.subs) if _ak(s) in pre_parts}
        res.pre_block = len(b.protected)
        if len(b.protected) != len(pre_parts):
            res.notes.append(
                f"Pre_a has {len(pre_parts)} conjunct(s) but only {len(b.protected)} of them appear verbatim among G_a's top-level conjuncts; the rest are not protected"
            )
    else:
        res.notes.append(
            "G_a is not a top-level conjunction after PASS A; there is no Pre_a block to protect"
        )
    cur = a
    for _ in range(budget.max_ab_iters):
        nxt = b.run(cur, (), dict(senv), "", top=True)
        nxt = pass_a(
            nxt,
            schema,
            res.log,
            res.counters,
            res.removed_by_rule,
            max_log=budget.max_log,
        )
        if _ak(nxt) == _ak(cur):
            break
        cur = nxt
        if isinstance(cur, And):
            b.protected = {i for i, s in enumerate(cur.subs) if _ak(s) in pre_parts}
        else:
            b.protected = set()
    if compact_adom:
        from .adom import compact, count as adom_count

        before = size(cur)
        cur = compact(schema, cur)
        if size(cur) != before:
            res.counters["ADOM_compact"] = res.counters.get("ADOM_compact", 0) + 1
            res.removed_by_rule["ADOM_compact"] = res.removed_by_rule.get(
                "ADOM_compact", 0
            ) + (before - size(cur))
            cur = pass_a(
                cur,
                schema,
                res.log,
                res.counters,
                res.removed_by_rule,
                max_log=budget.max_log,
            )
        res.adom_nodes = adom_count(cur)
    res.final = cur
    res.final_size = size(cur)
    return res


def normalize(
    domain,
    tool,
    guard: Formula,
    budget: Budget = DEFAULT_BUDGET,
    compact_adom: bool = False,
) -> Formula:
    return normalize_guard(domain, tool, guard, budget, compact_adom).final
