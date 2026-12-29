"""Optional, SMT-verified simplification before constructing proof obligations."""


from dataclasses import replace
from ..logic.formula import Adom, Top, size, EXT_RANGE, conj, implies
from .adom import compact, expand
from .normalize import pass_a
from . import smt


def reduce_adom(domain, formula, timeout_ms=1000):
    def candidate(f):
        if isinstance(f, Adom):
            return Top()
        if hasattr(f, "sub"):
            return replace(f, sub=candidate(f.sub))
        if hasattr(f, "subs"):
            return replace(f, subs=tuple(candidate(c) for c in f.subs))
        if hasattr(f, "body"):


            return replace(f, body=candidate(f.body), rng=EXT_RANGE)
        return f

    if size(formula) > 50000:
        return formula, "size limit"
    schema = domain.schema
    out = pass_a(expand(schema, candidate(compact(schema, pass_a(formula, schema)))), schema)
    if size(out) >= size(formula):
        return formula, "no reduction"
    result = smt.implies_valid(schema, Top(),
                               conj(implies(formula, out), implies(out, formula)),
                               timeout_ms, wall_ms=timeout_ms)
    return (out, "PROVED") if result.proved else (formula, result.status)
