"""Provide smt operations for relational shield synthesis."""

from __future__ import annotations
import hashlib
import os
import time
from dataclasses import dataclass
from typing import Dict, List, Mapping, Optional, Tuple
from ..logic.formula import (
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
)
from ..logic.instance import GENERIC, RIGID, Schema

try:
    import z3
except Exception:
    z3 = None


def constant_sorts(schema: Schema, *formulas: Formula) -> Dict[object, str]:
    known: Dict[object, str] = {}
    pending: List[Tuple[object, object]] = []

    def walk(f: Formula, env: Dict[str, str]) -> None:
        if isinstance(f, Atom):
            sig = schema.relations.get(f.rel)
            if sig is None:
                return
            for t, srt in zip(f.args, sig):
                if isinstance(t, Const):
                    _claim(t.value, srt)
        elif isinstance(f, Adom):
            if isinstance(f.arg, Const):
                _claim(f.arg.value, f.sort)
        elif isinstance(f, Eq):
            l, r = (f.left, f.right)
            ls = env.get(l.name) if isinstance(l, Var) else None
            rs = env.get(r.name) if isinstance(r, Var) else None
            if isinstance(l, Const) and rs is not None:
                _claim(l.value, rs)
            if isinstance(r, Const) and ls is not None:
                _claim(r.value, ls)
            if isinstance(l, Const) and isinstance(r, Const):
                pending.append((l.value, r.value))
        elif isinstance(f, Not):
            walk(f.sub, env)
        elif isinstance(f, (And, Or)):
            for sub in f.subs:
                walk(sub, env)
        elif isinstance(f, (Forall, Exists, AtLeast)):
            e2 = dict(env)
            e2[f.var] = f.sort
            walk(f.body, e2)

    def _claim(value: object, srt: str) -> None:
        prev = known.get(value)
        if prev is not None and prev != srt:
            raise ValueError(
                f"constant {value!r} occurs at sort {prev!r} and at sort {srt!r}; a value that names two sorts is a specification defect, not something to disambiguate here"
            )
        known[value] = srt

    for f in formulas:
        walk(f, {})
    changed = True
    while changed:
        changed = False
        for a, b in pending:
            if a in known and b not in known:
                _claim(b, known[a])
                changed = True
            elif b in known and a not in known:
                _claim(a, known[b])
                changed = True
    return known


RESOURCE_LIMIT = "RESOURCE_LIMIT"
WALL_TIMEOUT = "TIMEOUT"
PLAIN_UNKNOWN = "UNKNOWN"
_REASON_RESOURCE = (
    "canceled",
    "cancelled",
    "max. resource limit exceeded",
    "resource limits",
)
_REASON_WALL = ("timeout", "max. time exceeded")


@dataclass
class SmtResult:
    status: str
    detail: str = ""
    reason_unknown: str = ""
    rlimit_used: Optional[int] = None
    rlimit_budget: Optional[int] = None

    @property
    def proved(self) -> bool:
        return self.status == "PROVED"

    @property
    def unknown_kind(self) -> str:
        if self.status != "UNKNOWN":
            return ""
        why = (self.reason_unknown or "").strip().lower()
        if any((k in why for k in _REASON_WALL)):
            return WALL_TIMEOUT
        if any((k in why for k in _REASON_RESOURCE)):
            if (
                self.rlimit_used is None
                or self.rlimit_budget is None
                or self.rlimit_used >= self.rlimit_budget
            ):
                return RESOURCE_LIMIT
        return PLAIN_UNKNOWN


class Encoder:

    def __init__(self, schema: Schema, ctx=None) -> None:
        if z3 is None:
            raise RuntimeError("z3 is not available")
        self.schema = schema
        self.ctx = z3.Context() if ctx is None else ctx
        c = self.ctx
        self.bool_sort = z3.BoolSort(c)
        self.sorts: Dict[str, object] = {}
        self.rigid_consts: Dict[object, object] = {}
        self.adom: Dict[str, object] = {}
        for name, s in schema.sorts.items():
            if s.kind == RIGID:
                dt = z3.Datatype(f"S_{name}", ctx=c)
                for i, v in enumerate(s.values):
                    dt.declare(f"c{i}")
                D = dt.create()
                self.sorts[name] = D
                for i, v in enumerate(s.values):
                    self.rigid_consts[v] = getattr(D, f"c{i}")
            else:
                S = z3.DeclareSort(f"S_{name}", ctx=c)
                self.sorts[name] = S
                self.adom[name] = z3.Function(f"Adom_{name}", S, self.bool_sort)
        self.rels: Dict[str, object] = {}
        for rel, sig in schema.relations.items():
            self.rels[rel] = z3.Function(
                rel, *[self.sorts[s] for s in sig], self.bool_sort
            )
        self.named_consts: Dict[object, object] = {}
        self._named_by_sort: Dict[str, List[object]] = {}

    def declare_named_constants(self, *formulas: Formula) -> None:
        if not formulas:
            return
        found = constant_sorts(self.schema, *formulas)
        fresh: Dict[str, List[object]] = {}
        for value, srt in found.items():
            if value in self.named_consts:
                continue
            kind = self.schema.sorts[srt].kind if srt in self.schema.sorts else None
            if kind != GENERIC:
                if kind == RIGID and value not in self.rigid_consts:
                    raise ValueError(
                        f"constant {value!r} occurs at rigid sort {srt!r} but is not among that sort's declared values {tuple(self.schema.sorts[srt].values)!r}"
                    )
                continue
            if value in self.rigid_consts:
                raise ValueError(
                    f"constant {value!r} is a declared value of a rigid sort and also occurs at generic sort {srt!r}; the two readings are different elements"
                )
            fresh.setdefault(srt, []).append(value)
        for srt, values in fresh.items():
            existing = self._named_by_sort.setdefault(srt, [])
            for value in values:
                existing.append(value)
            existing.sort(key=repr)
            for i, value in enumerate(existing):
                self.named_consts[value] = z3.Const(f"K!{srt}!{i}", self.sorts[srt])

    def named_constant_axioms(self) -> List[object]:
        out: List[object] = []
        for srt, values in sorted(self._named_by_sort.items()):
            if len(values) < 2:
                continue
            out.append(z3.Distinct(*[self.named_consts[v] for v in values]))
        return out

    def solver(self):
        return z3.Solver(ctx=self.ctx)

    def adom_axioms(self) -> List[object]:
        out = []
        for name, s in self.schema.sorts.items():
            if s.kind != GENERIC:
                continue
            S = self.sorts[name]
            x = z3.Const(f"__x_{name}", S)
            disjuncts = []
            for rel, sig in self.schema.relations.items():
                for pos, si in enumerate(sig):
                    if si != name:
                        continue
                    ys = [
                        z3.Const(f"__y_{rel}_{pos}_{i}", self.sorts[sj])
                        for i, sj in enumerate(sig)
                    ]
                    args = [x if i == pos else ys[i] for i in range(len(sig))]
                    body = self.rels[rel](*args)
                    others = [ys[i] for i in range(len(sig)) if i != pos]
                    disjuncts.append(z3.Exists(others, body) if others else body)
            rhs = z3.Or(*disjuncts) if disjuncts else z3.BoolVal(False, self.ctx)
            out.append(z3.ForAll([x], self.adom[name](x) == rhs))
        return out

    def term(self, t: Term, env: Mapping[str, object]) -> object:
        if isinstance(t, Const):
            if t.value in self.rigid_consts:
                return self.rigid_consts[t.value]
            if t.value in self.named_consts:
                return self.named_consts[t.value]
            raise ValueError(
                f"constant {t.value!r} is neither a declared rigid value nor a specification-named constant; call Encoder.declare_named_constants(<the formulas>) first, or the sort of this occurrence could not be inferred (an equality between two constants that occur nowhere else is the only way that happens)"
            )
        return env[t.name]

    def encode(
        self,
        f: Formula,
        env: Mapping[str, object],
        unrelativised: frozenset = frozenset(),
    ) -> object:
        return self._enc(f, env, unrelativised, 0)

    def _binder(self, sort: str, level: int, index: Optional[int] = None) -> object:
        name = f"q{level}!{sort}" if index is None else f"q{level}!{sort}!{index}"
        return z3.Const(name, self.sorts[sort])

    def _enc(
        self, f: Formula, env: Mapping[str, object], unrel: frozenset, level: int = 0
    ) -> object:
        if isinstance(f, Top):
            return z3.BoolVal(True, self.ctx)
        if isinstance(f, Bot):
            return z3.BoolVal(False, self.ctx)
        if isinstance(f, Atom):
            return self.rels[f.rel](*[self.term(t, env) for t in f.args])
        if isinstance(f, Eq):
            return self.term(f.left, env) == self.term(f.right, env)
        if isinstance(f, Adom):
            from ..logic.relativise import occurs

            probe = "__adomx"
            g = occurs(self.schema, f.sort, probe)
            e2 = dict(env)
            e2[probe] = self.term(f.arg, env)
            return self._enc(g, e2, unrel, level)
        if isinstance(f, Not):
            return z3.Not(self._enc(f.sub, env, unrel, level))
        if isinstance(f, And):
            return (
                z3.And(*[self._enc(s, env, unrel, level) for s in f.subs])
                if f.subs
                else z3.BoolVal(True, self.ctx)
            )
        if isinstance(f, Or):
            return (
                z3.Or(*[self._enc(s, env, unrel, level) for s in f.subs])
                if f.subs
                else z3.BoolVal(False, self.ctx)
            )
        if isinstance(f, (Forall, Exists)):
            x = self._binder(f.sort, level)
            e2 = dict(env)
            e2[f.var] = x
            body = self._enc(f.body, e2, unrel, level + 1)
            return (
                z3.ForAll([x], body) if isinstance(f, Forall) else z3.Exists([x], body)
            )
        if isinstance(f, AtLeast):
            xs = [self._binder(f.sort, level, i) for i in range(f.n)]
            conds = []
            for x in xs:
                e2 = dict(env)
                e2[f.var] = x
                b = self._enc(f.body, e2, unrel, level + 1)
                conds.append(b)
            distinct = [xs[i] != xs[j] for i in range(f.n) for j in range(i + 1, f.n)]
            return (
                z3.Exists(xs, z3.And(*conds, *distinct))
                if xs
                else z3.BoolVal(True, self.ctx)
            )
        raise TypeError(f"unknown formula node {f!r}")


RLIMIT_PER_MS = 2000
RANDOM_SEED = 0


def _bounded_wall_ms(requested: int) -> int:
    if DEADLINE is None:
        return requested
    remaining = int(1000 * (DEADLINE - time.monotonic()))
    if remaining <= 0:
        raise BudgetExceeded()
    return min(requested, max(1, remaining))


def _configure(s, timeout_ms: int) -> int:
    s.set("random_seed", RANDOM_SEED)
    s.set("rlimit", max(1, timeout_ms) * RLIMIT_PER_MS)
    s.set("timeout", _bounded_wall_ms(min(max(timeout_ms, 300000), int(os.environ.get("RELSHIELD_SMT_WALL_MS", "300000")))))
    if os.environ.get("RELSHIELD_SMT_MEMORY_MB"):
        s.set("max_memory", int(os.environ["RELSHIELD_SMT_MEMORY_MB"]))
    return max(1, timeout_ms) * RLIMIT_PER_MS


CERTIFY_RLIMIT = 200000000


def configure_certifying(s) -> int:
    s.set("random_seed", RANDOM_SEED)
    s.set("rlimit", CERTIFY_RLIMIT)
    s.set("timeout", _bounded_wall_ms(min(600000, int(os.environ.get("RELSHIELD_SMT_WALL_MS", "600000")))))
    if os.environ.get("RELSHIELD_SMT_MEMORY_MB"):
        s.set("max_memory", int(os.environ["RELSHIELD_SMT_MEMORY_MB"]))
    return CERTIFY_RLIMIT


def _unknown_result(s, budget: Optional[int], detail: str) -> SmtResult:
    why = ""
    used: Optional[int] = None
    try:
        why = str(s.reason_unknown())
    except Exception:
        why = ""
    try:
        used = int({k: v for k, v in s.statistics()}.get("rlimit count"))
    except Exception:
        used = None
    return SmtResult(
        "UNKNOWN", detail, reason_unknown=why, rlimit_used=used, rlimit_budget=budget
    )


TRACE_CERTIFY = os.environ.get("RELSHIELD_TRACE_CERTIFY") == "1"
CERTIFY_TRACE: List[dict] = []


def implies_valid(
    schema: Schema,
    x: Formula,
    y: Formula,
    timeout_ms: int = 20000,
    certifying: bool = False,
    preprocess: bool = False,
    wall_ms: Optional[int] = None,
) -> SmtResult:
    if z3 is None:
        return SmtResult("UNAVAILABLE", "z3 not installed")
    try:
        enc = Encoder(schema)
        enc.declare_named_constants(x, y)
        s = (z3.Then(z3.Tactic("simplify", ctx=enc.ctx),
                     z3.Tactic("ctx-solver-simplify", ctx=enc.ctx),
                     z3.Tactic("smt", ctx=enc.ctx)).solver()
             if preprocess else enc.solver())
        if certifying:
            budget = configure_certifying(s)
        else:
            budget = _configure(s, timeout_ms)
        if wall_ms is not None:
            s.set("timeout", _bounded_wall_ms(max(1, min(wall_ms, int(os.environ.get("RELSHIELD_SMT_WALL_MS", str(wall_ms)))))))
        for ax in enc.named_constant_axioms():
            s.add(ax)
        s.add(enc.encode(x, {}))
        s.add(z3.Not(enc.encode(y, {})))
    except Exception as e:
        return SmtResult(
            "UNAVAILABLE", f"encoding error, the question was never asked: {e}"
        )
    try:
        t0 = time.time()
        r = s.check()
        if certifying and TRACE_CERTIFY:
            stats = {k: v for k, v in s.statistics()}
            CERTIFY_TRACE.append(
                {
                    "query_sha": hashlib.sha256(s.sexpr().encode()).hexdigest()[:16],
                    "query_len": len(s.sexpr()),
                    "status": str(r),
                    "rlimit": stats.get("rlimit count"),
                    "rlimit_budget": CERTIFY_RLIMIT,
                    "seconds": round(time.time() - t0, 3),
                }
            )
    except Exception as e:
        return SmtResult("UNKNOWN", f"encoding/solver error: {e}")
    if r == z3.unsat:
        return SmtResult("PROVED", "implication valid in every structure")
    if r == z3.sat:
        return SmtResult("COUNTEREXAMPLE", "a (possibly infinite) countermodel exists")
    return _unknown_result(s, budget, str(r))


class BudgetExceeded(BaseException):
    pass


DEADLINE = None


def _check_deadline():
    if DEADLINE is not None and time.monotonic() > DEADLINE:
        raise BudgetExceeded()


def implies_conjunction_valid(schema, x, y, timeout_ms=20000, certifying=False):


    if z3 is None:
        return SmtResult("UNAVAILABLE", "z3 not installed")
    def conjuncts(f):
        if isinstance(f, And):
            return [c for child in f.subs for c in conjuncts(child)]
        if isinstance(f, Forall):

            return [Forall(f.var,f.sort,c,f.rng) for c in conjuncts(f.body)]
        if isinstance(f, Or):


            positions=[i for i,c in enumerate(f.subs) if isinstance(c,And)]
            if len(positions)==1:
                index=positions[0]
                child=f.subs[index]
                if len(child.subs)<=32:
                    return [c for part in child.subs for c in conjuncts(Or(f.subs[:index]+(part,)+f.subs[index+1:]))]
        return [f]
    from ..logic.simplify import alpha_key
    parts = conjuncts(y)
    lhs_keys = {alpha_key(c) for c in conjuncts(x)}


    from ..logic.formula import size
    premises = list(x.subs) if isinstance(x,And) else []
    premises = sorted((p for p in premises if size(p)<=5000),key=size)[:3]
    try:
        enc = Encoder(schema)
        enc.declare_named_constants(x, y)
        encoded_x = enc.encode(x, {})
        axioms = enc.named_constant_axioms()
        incremental = os.environ.get("RELSHIELD_INCREMENTAL_CERTIFY", "0") == "1"
        solver = enc.solver() if incremental else None
        if incremental:
            solver.add(*axioms)
            solver.add(encoded_x)
        unknown = None
        for i, part in enumerate(parts):
            _check_deadline()
            if isinstance(part, Top) or alpha_key(part) in lhs_keys:
                continue
            if os.environ.get("RELSHIELD_PRUNE_ANTECEDENT", "1") == "1" and size(part)<=6000:
                discharged=False
                for premise in premises:
                    small=implies_valid(schema,premise,part,timeout_ms=500,certifying=False)
                    if small.proved:
                        discharged=True
                        if TRACE_CERTIFY:
                            import json
                            print(json.dumps({"event":"obligation", "index":i,"total":len(parts),
                                              "status":"unsat","method":"antecedent_subset",
                                              "premise_nodes":size(premise),"nodes":size(part)}),flush=True)
                        break
                if discharged:
                    continue
            if incremental:
                solver.push()
            else:
                solver = enc.solver()
                solver.add(*axioms)
                solver.add(encoded_x)
            budget = configure_certifying(solver) if certifying else _configure(solver, timeout_ms)
            solver.add(z3.Not(enc.encode(part, {})))
            t0 = time.monotonic()
            if TRACE_CERTIFY:
                import json
                from ..logic.formula import size
                print(json.dumps({"event":"obligation_start", "index":i,
                                  "nodes":size(part),"total":len(parts)}),flush=True)
            verdict = solver.check()
            record = {"event":"obligation", "index":i, "total":len(parts),
                      "status":str(verdict), "seconds":round(time.monotonic()-t0,4)}
            if TRACE_CERTIFY:
                import json
                CERTIFY_TRACE.append(record)
                print(json.dumps(record),flush=True)
            if verdict == z3.sat:
                if incremental:
                    solver.pop()
                return SmtResult("COUNTEREXAMPLE", f"conjunct {i} refuted")
            if verdict != z3.unsat:
                unknown = _unknown_result(solver, budget, f"conjunct {i} unresolved")
            if incremental:
                solver.pop()
            else:
                solver = None
        return unknown or SmtResult("PROVED", f"all {len(parts)} conjuncts proved with a shared antecedent")
    except Exception as e:
        if TRACE_CERTIFY:
            import json
            print(json.dumps({"event":"obligation_error", "detail":str(e)}),flush=True)
        return SmtResult("UNAVAILABLE", f"split implication error: {e}")


def equivalent_valid(
    schema: Schema, x: Formula, y: Formula, timeout_ms: int = 20000
) -> SmtResult:
    a = implies_valid(schema, x, y, timeout_ms)
    if not a.proved:
        return a
    return implies_valid(schema, y, x, timeout_ms)


def adom_unchanged_for_sort(
    schema: Schema,
    sort: str,
    pre: Formula,
    post: Formula,
    adom_var: str,
    closure: List[Tuple[str, str, Optional[Formula]]],
    timeout_ms: int = 8000,
) -> SmtResult:
    if z3 is None:
        return SmtResult("UNAVAILABLE", "z3 not installed")
    try:
        enc = Encoder(schema)
        enc.declare_named_constants(
            pre, post, *[c for _n, _s, c in closure if c is not None]
        )
        s = enc.solver()
        budget = _configure(s, timeout_ms)
        for ax in enc.named_constant_axioms():
            s.add(ax)
        env: Dict[str, object] = {}
        for i, (name, srt, cond) in enumerate(closure):
            env[name] = z3.Const(f"__cl{i}!{srt}", enc.sorts[srt])
        for name, srt, cond in closure:
            if cond is not None:
                s.add(enc.encode(cond, env))
        z = z3.Const(f"__adom!{sort}", enc.sorts[sort])
        env[adom_var] = z
        unrel = frozenset({adom_var})
        a = enc.encode(pre, env, unrel)
        b = enc.encode(post, env, unrel)
        s.add(a != b)
    except Exception as e:
        return SmtResult(
            "UNAVAILABLE", f"encoding error, the question was never asked: {e}"
        )
    try:
        r = s.check()
    except Exception as e:
        return SmtResult("UNKNOWN", f"encoding/solver error: {e}")
    if r == z3.unsat:
        return SmtResult("PROVED", f"branch leaves the {sort} active domain unchanged")
    if r == z3.sat:
        return SmtResult(
            "COUNTEREXAMPLE", f"branch may change the {sort} active domain"
        )
    return _unknown_result(s, budget, str(r))
