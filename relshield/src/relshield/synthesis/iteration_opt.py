"""Generic, equivalence-preserving simplification for fixed-point iterates."""


from types import SimpleNamespace
import os
import time
from ..logic.formula import Top, And, conj, size
from ..logic.simplify import alpha_key
from .normalize import Budget, normalize_guard

_PRUNE_CACHE = {}


def normalize_iterate(domain, formula):
    neutral = SimpleNamespace(params=(), guard=Top())
    budget = Budget(use_solver=False, max_ab_iters=1, max_log=0,
                    pass_b_max_nodes=50000)
    out = normalize_guard(domain, neutral, formula, budget,
                          compact_adom=False).final
    if not isinstance(out,And) or os.environ.get("RELSHIELD_PRUNE_CONJUNCTS", "1") != "1":
        return out


    from . import smt
    kept=[]
    queries=0
    for part in out.subs:
        prefix=conj(*kept)
        if kept and queries<8 and size(part)<=5000 and size(prefix)<=10000:
            key=(id(domain.schema),alpha_key(prefix),alpha_key(part))
            hit=_PRUNE_CACHE.get(key)
            status=hit[1] if hit is not None and hit[0] is domain.schema else None
            if status is None:
                queries+=1
                started=time.monotonic()
                result=smt.implies_valid(domain.schema,prefix,part,timeout_ms=250)
                status=result.status
                if len(_PRUNE_CACHE)>2000:
                    _PRUNE_CACHE.clear()
                _PRUNE_CACHE[key]=(domain.schema,status)
                if os.environ.get("RELSHIELD_TRACE_ITERATION")=="1":
                    import json
                    print(json.dumps({"event":"redundancy_check","status":status,"nodes":size(part),
                                      "seconds":round(time.monotonic()-started,4)}),flush=True)
            if status=="PROVED":
                continue
        kept.append(part)
    return conj(*kept)
