"""Test covered predecessor."""

import itertools
import os
from pathlib import Path
import sys
import time
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "relshield/src"))
from relshield.logic.formula import Atom, Bot, Not, Top, conj
from relshield.logic.instance import Schema, Instance
from relshield.logic.evaluate import holds
from relshield.spec.domain import Assign, Branch, Domain, Policy, Problem, ToolSpec
from relshield.synthesis import smt
from relshield.synthesis.fixpoint import iterate_fixpoint, default_certifiers
from relshield.synthesis.predecessor_opt import CoveredPredecessor
from relshield.synthesis.wp import F, eval_domain_for_wp


def example(gap=False, nondeterministic=False, event=True):
    s = Schema({}, {"Toggle": (), "Armed": (), "Bad": (), "Gap": ()})
    toggle, armed, bad, gap_atom = [Atom(r, ()) for r in s.relations]
    on = ToolSpec(
        "on",
        (),
        guard=conj(Not(toggle), Not(gap_atom)) if gap else Not(toggle),
        branches=(Branch("on", assign={"Toggle": Assign((), Top())}),),
    )
    off_branches = [Branch("off", assign={"Toggle": Assign((), Bot())})]
    if nondeterministic:
        off_branches.append(Branch("bad", assign={"Bad": Assign((), Top())}))
    off = ToolSpec("off", (), guard=toggle, branches=tuple(off_branches))
    arm = ToolSpec(
        "arm",
        (),
        guard=Not(armed),
        branches=(Branch("arm", assign={"Armed": Assign((), Top())}),),
    )
    tick = ToolSpec(
        "tick",
        (),
        guard=armed,
        branches=(Branch("tick", assign={"Bad": Assign((), Top())}),),
        controllable=False,
    )
    tools = (on, off, arm, tick) if event else (on, off, arm)
    return Problem(
        Domain("unrelated-propositional-model", s, tools), Policy("safe", Not(bad)), ()
    )


class CoveredPredecessorChecks(unittest.TestCase):
    def setUp(self):
        self.env = patch.dict(
            os.environ,
            {
                "RELSHIELD_SMT_WALL_MS": "1000",
                "RELSHIELD_SMT_MEMORY_MB": "384",
                "RELSHIELD_OPTIMIZE_COVERED_PREDECESSOR": "1",
            },
        )
        self.env.start()
        self.addCleanup(self.env.stop)

    def test_union_of_safe_tools_covers_without_one_universal_tool(self):
        p = example()
        x = conj(p.policy.psi, Not(Atom("Armed", ())))
        opt = CoveredPredecessor(p)
        y = opt.simplify_step(x)
        self.assertIsNotNone(y)
        self.assertEqual(opt.records[-1]["preserving_tools"], ["on", "off"])
        self.assertTrue(
            smt.equivalent_valid(
                p.domain.schema, conj(x, F(p.domain, p.policy.psi, x)), y
            ).proved
        )

        for tool in p.domain.controllable_tools[:2]:
            self.assertEqual(
                smt.implies_valid(p.domain.schema, x, tool.guard).status,
                "COUNTEREXAMPLE",
            )

    def test_coverage_gap_declines_rewrite(self):
        p = example(gap=True)
        x = conj(p.policy.psi, Not(Atom("Armed", ())))
        self.assertIsNone(CoveredPredecessor(p).simplify_step(x))

    def test_one_safe_outcome_does_not_license_a_demonic_tool(self):
        p = example(nondeterministic=True)
        x = conj(p.policy.psi, Not(Atom("Armed", ())))
        opt = CoveredPredecessor(p)
        self.assertIsNone(opt.simplify_step(x))
        self.assertNotIn("off", opt.records[-1]["preserving_tools"])

    def test_unknown_keeps_the_original_iteration(self):
        p = example()
        with patch.object(smt, "implies_valid", return_value=smt.SmtResult("UNKNOWN")):
            self.assertIsNone(CoveredPredecessor(p).simplify_step(p.policy.psi))

    def test_uncontrollable_violation_is_still_present(self):
        p = example()
        x = p.policy.psi
        y = CoveredPredecessor(p).simplify_step(x)
        self.assertIsNotNone(y)
        self.assertEqual(
            smt.implies_valid(p.domain.schema, x, y).status, "COUNTEREXAMPLE"
        )

    def test_deadlock_without_enabled_calls_is_not_removed(self):
        p = example()
        p = Problem(Domain("deadlock", p.domain.schema, ()), p.policy, ())
        self.assertIsNone(CoveredPredecessor(p).simplify_step(p.policy.psi))
        self.assertTrue(
            smt.equivalent_valid(
                p.domain.schema, p.policy.psi, F(p.domain, p.policy.psi, p.policy.psi)
            ).proved
        )

    def test_fixed_point_and_permissions_match_exhaustive_concrete_game(self):
        from relshield.semantics.concrete import Semantics

        p = example()
        sem = Semantics(p.domain)
        rels = tuple(p.domain.schema.relations)
        states = [
            Instance.build(p.domain.schema, {r: [()] for r, b in zip(rels, bits) if b})
            for bits in itertools.product((False, True), repeat=len(rels))
        ]
        win = {d for d in states if holds(d, p.policy.psi)}
        while True:
            nxt = set()
            for d in win:
                calls = sem.enabled_controllable(d)
                events = sem.enabled_uncontrollable(d)
                if (
                    not calls
                    or any(all(s in win for s in sem.successors(d, c)) for c in calls)
                ) and all(s in win for e in events for s in sem.successors(d, e)):
                    nxt.add(d)
            if nxt == win:
                break
            win = nxt
        results = []
        for enabled in ("0", "1"):
            with patch.dict(
                os.environ, {"RELSHIELD_OPTIMIZE_COVERED_PREDECESSOR": enabled}
            ):
                fx = iterate_fixpoint(p, default_certifiers(p, 1000), max_iters=5)
            self.assertTrue(fx.certified)
            results.append(fx)
            for d in states:
                self.assertEqual(
                    holds(d, fx.W, {}, eval_domain_for_wp(p.domain, d, (), fx.W)),
                    d in win,
                )
                if d in win:
                    for c in sem.enabled_controllable(d):
                        predicted = all(
                            holds(
                                s, fx.W, {}, eval_domain_for_wp(p.domain, s, (), fx.W)
                            )
                            for s in sem.successors(d, c)
                        )
                        self.assertEqual(
                            predicted, all(s in win for s in sem.successors(d, c))
                        )
        self.assertTrue(
            smt.equivalent_valid(p.domain.schema, results[0].W, results[1].W).proved
        )
        if any("predecessor_optimization" in row for row in results[1].rounds):
            self.assertEqual(results[1].level, "L1")

    def test_first_step_success_never_enters_new_path(self):
        p = example(event=False)
        with patch.object(
            CoveredPredecessor,
            "simplify_step",
            side_effect=AssertionError("must not run"),
        ):
            fx = iterate_fixpoint(p, default_certifiers(p, 1000), max_iters=5)
        self.assertTrue(fx.certified)
        self.assertEqual(fx.horizon, 1)

    def test_existing_identity_path_never_enters_new_path(self):
        p = example()
        idle = ToolSpec("read", (), branches=(Branch("read"),))
        p = Problem(
            Domain(p.domain.name, p.domain.schema, (*p.domain.tools, idle)),
            p.policy,
            (),
        )
        with patch.object(
            CoveredPredecessor,
            "simplify_step",
            side_effect=AssertionError("must not run"),
        ):
            fx = iterate_fixpoint(p, default_certifiers(p, 1000), max_iters=5)
        self.assertTrue(fx.certified)
        self.assertEqual(fx.horizon, 2)

    def test_local_timeout_falls_back_and_restores_outer_deadline(self):
        p = example()
        with patch.object(smt, "DEADLINE", None):
            self.assertIsNone(
                CoveredPredecessor(p, wall_s=-1).simplify_step(p.policy.psi)
            )
            self.assertIsNone(smt.DEADLINE)
        expiry = time.monotonic() - 1
        with patch.object(smt, "DEADLINE", expiry):
            with self.assertRaises(smt.BudgetExceeded):
                CoveredPredecessor(p).simplify_step(p.policy.psi)
            self.assertEqual(smt.DEADLINE, expiry)


if __name__ == "__main__":
    unittest.main()
