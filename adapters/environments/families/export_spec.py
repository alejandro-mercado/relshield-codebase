"""Serialize relational inputs for inspection and independent evaluation."""

from __future__ import annotations
import json
import sys
from pathlib import Path
from relshield.logic import formula as F
from relshield.logic.instance import GENERIC, RIGID, Instance
from relshield.spec.domain import Domain, Policy, Problem
import vendorpaths as _VP

_OK = (str, int, float, bool)


def enc_val(v):
    if isinstance(v, bool) or not isinstance(v, _OK):
        if not isinstance(v, _OK):
            raise TypeError(
                f"value {v!r} of type {type(v).__name__} is not JSON-scalar; the export refuses rather than guessing"
            )
    return {"ty": type(v).__name__, "v": v}


def enc_term(t):
    if isinstance(t, F.Var):
        return {"t": "v", "n": t.name}
    if isinstance(t, F.Const):
        return {"t": "c", "v": enc_val(t.value)}
    raise TypeError(f"unknown term {t!r}")


def enc(f):
    if isinstance(f, F.Top):
        return {"t": "T"}
    if isinstance(f, F.Bot):
        return {"t": "F"}
    if isinstance(f, F.Atom):
        return {"t": "A", "r": f.rel, "a": [enc_term(x) for x in f.args]}
    if isinstance(f, F.Eq):
        return {"t": "=", "l": enc_term(f.left), "r": enc_term(f.right)}
    if isinstance(f, F.Not):
        return {"t": "~", "s": enc(f.sub)}
    if isinstance(f, F.And):
        return {"t": "&", "s": [enc(x) for x in f.subs]}
    if isinstance(f, F.Or):
        return {"t": "|", "s": [enc(x) for x in f.subs]}
    if isinstance(f, F.Forall):
        return {"t": "!", "v": f.var, "so": f.sort, "b": enc(f.body), "rng": f.rng}
    if isinstance(f, F.Exists):
        return {"t": "?", "v": f.var, "so": f.sort, "b": enc(f.body), "rng": f.rng}
    if isinstance(f, F.AtLeast):
        return {
            "t": "#",
            "n": f.n,
            "v": f.var,
            "so": f.sort,
            "b": enc(f.body),
            "rng": f.rng,
        }
    raise TypeError(f"unknown formula node {f!r}")


def enc_schema(sch):
    return {
        "sorts": {
            n: {"kind": s.kind, "values": [enc_val(v) for v in s.values]}
            for n, s in sch.sorts.items()
        },
        "relations": {r: list(sig) for r, sig in sch.relations.items()},
    }


def enc_branch(b):
    return {
        "name": b.name,
        "pre": enc(b.pre),
        "fresh": [[v, s] for v, s in b.fresh],
        "choose": [[v, s] for v, s in b.choose],
        "choose_cond": enc(b.choose_cond),
        "assign": {
            rel: {"params": list(a.params), "body": enc(a.body)}
            for rel, a in b.assign.items()
        },
    }


def enc_tool(t):
    return {
        "name": t.name,
        "params": [[p, s] for p, s in t.params],
        "controllable": bool(t.controllable),
        "guard": enc(t.guard),
        "branches": [enc_branch(b) for b in t.branches],
    }


def enc_domain(d):
    return {
        "name": d.name,
        "schema": enc_schema(d.schema),
        "tools": [enc_tool(t) for t in d.tools],
        "integrity": [enc(ic) for ic in d.integrity],
    }


def enc_inst(inst):
    return {
        rel: sorted(
            [[enc_val(v) for v in tup] for tup in inst.facts.get(rel, frozenset())],
            key=lambda row: json.dumps(row, sort_keys=True),
        )
        for rel in inst.schema.relations
    }
