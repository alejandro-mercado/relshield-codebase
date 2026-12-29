"""Prove when state-changing calls make the controllable predecessor clause redundant."""


import time
from types import SimpleNamespace

from ..logic.formula import Not, Top, conj, size
from ..logic.simplify import simplify
from . import smt
from .normalize import Budget, normalize_guard
from .proof_opt import reduce_adom
from .wp import all_calls_keep, no_controllable_call_enabled


class CoveredPredecessor:
    def __init__(self, problem, wall_s=3.0):
        self.problem = problem
        self.wall_s = wall_s
        self.coverage_cache = {}
        self.records = []

    def _normal(self, f):
        return normalize_guard(
            self.problem.domain, SimpleNamespace(params=(), guard=Top()), f,
            Budget(use_solver=False, max_ab_iters=1, max_log=0),
            compact_adom=False,
        ).final

    def simplify_step(self, x):

        from .fixpoint import SymbolicBudgetExceeded
        dom = self.problem.domain
        started = time.monotonic()
        old_deadline = smt.DEADLINE
        deadline = started + self.wall_s
        if old_deadline is not None:
            deadline = min(deadline, old_deadline)
        record = {"input_nodes": size(x), "accepted": False, "queries": []}
        self.records.append(record)
        if size(x) > 10000:
            record["reason"] = "input size limit"
            return None
        smt.DEADLINE = deadline

        def query(lhs, rhs, label):
            smt._check_deadline()
            t0 = time.monotonic()
            r = smt.implies_valid(dom.schema, lhs, rhs, timeout_ms=750,
                                  preprocess=True, wall_ms=750)
            record["queries"].append({"obligation": label, "status": r.status,
                "reason": r.reason_unknown, "seconds": round(time.monotonic()-t0, 6)})
            return r.proved

        try:
            proof_x, reduction = reduce_adom(dom, x, timeout_ms=750)
            record["reduction"] = {"status": reduction, "nodes": size(proof_x)}
            safe_tools = []
            for tool in dom.controllable_tools:
                rhs = self._normal(all_calls_keep(dom, proof_x, tools=[tool],
                                                 identity_fast_path=True))
                if query(proof_x, rhs, "preservation:" + tool.name):
                    safe_tools.append(tool)
            record["preserving_tools"] = [t.name for t in safe_tools]
            if not safe_tools:
                record["reason"] = "no universally preserving tool proved"
                return None


            key = tuple(t.name for t in safe_tools)
            if key in self.coverage_cache:
                record["coverage_cached"] = True
            else:
                any_enabled = Not(no_controllable_call_enabled(dom))
                safe_enabled = Not(no_controllable_call_enabled(dom, tools=safe_tools))
                if not query(any_enabled, safe_enabled, "enabled-call coverage"):
                    record["reason"] = "availability coverage not proved"
                    return None
                self.coverage_cache[key] = True
            smt._check_deadline()
            out = simplify(conj(x, self.problem.policy.psi,
                                all_calls_keep(dom, proof_x,
                                               tools=dom.uncontrollable_tools,
                                               identity_fast_path=True)))
            record.update(accepted=True, output_nodes=size(out))
            return out
        except SymbolicBudgetExceeded:
            if old_deadline is not None and time.monotonic() >= old_deadline:
                raise
            record["reason"] = "optimization time limit"
            return None
        finally:
            smt.DEADLINE = old_deadline
            record["seconds"] = round(time.monotonic()-started, 6)
