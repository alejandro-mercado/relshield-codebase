"""Test iteration optimizations."""

from pathlib import Path
import itertools
import os
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "relshield/src"))
from relshield.logic.formula import Atom, Not, Top, And, Or, Forall, Exists, Var, size
from relshield.logic.instance import Schema, Instance, Sort, GENERIC
from relshield.logic.evaluate import holds
from relshield.spec.domain import Assign, Branch, ToolSpec, Domain, Policy, Problem
from relshield.synthesis import smt
from relshield.synthesis.fixpoint import iterate_fixpoint, default_certifiers
from relshield.synthesis.iteration_opt import normalize_iterate
from relshield.synthesis.wp import F, eval_domain_for_wp


class OptimizationChecks(unittest.TestCase):
    def test_split_preserves_disjunction_and_refutes_one_false_conjunct(self):
        schema = Schema({}, {"P": (), "Q": ()})
        p, q = Atom("P", ()), Atom("Q", ())
        self.assertTrue(
            smt.implies_conjunction_valid(schema, Top(), Or((p, Not(p)))).proved
        )
        self.assertEqual(
            smt.implies_conjunction_valid(schema, p, And((p, q))).status,
            "COUNTEREXAMPLE",
        )
        self.assertTrue(
            smt.implies_conjunction_valid(schema, p, And((p, Or((p, q))))).proved
        )

    def test_subset_failure_falls_back_to_all_premises(self):
        schema = Schema({}, {"P": (), "Q": ()})
        p, q = Atom("P", ()), Atom("Q", ())
        equivalent = Or((And((p, q)), And((Not(p), Not(q)))))
        self.assertTrue(
            smt.implies_conjunction_valid(schema, And((p, q)), equivalent).proved
        )
        self.assertEqual(
            smt.implies_conjunction_valid(schema, p, equivalent).status,
            "COUNTEREXAMPLE",
        )

    def test_alpha_normalization_is_equivalent(self):
        schema = Schema({"id": Sort("id", GENERIC)}, {"P": ("id",)})
        f = And(
            (
                Forall("x", "id", Atom("P", (Var("x"),))),
                Forall("y", "id", Atom("P", (Var("y"),))),
            )
        )
        domain = Domain("alpha", schema, ())
        g = normalize_iterate(domain, f)
        self.assertLess(size(g), size(f))
        self.assertTrue(smt.equivalent_valid(schema, f, g).proved)

    def test_split_quantified_guarded_conjunction_is_exact(self):
        schema = Schema(
            {"id": Sort("id", GENERIC)}, {r: ("id",) for r in ("P", "Q", "R")}
        )
        p, q, r = [Atom(name, (Var("x"),)) for name in ("P", "Q", "R")]
        lhs = Forall("x", "id", And((q, r)))
        rhs = Forall("x", "id", Or((p, And((q, r)))))
        self.assertTrue(smt.implies_conjunction_valid(schema, lhs, rhs).proved)
        self.assertEqual(
            smt.implies_conjunction_valid(schema, Forall("x", "id", q), rhs).status,
            "COUNTEREXAMPLE",
        )

    def test_existential_witness_is_not_split(self):
        schema = Schema({"id": Sort("id", GENERIC)}, {r: ("id",) for r in ("P", "Q")})
        p, q = [Atom(name, (Var("x"),)) for name in ("P", "Q")]
        lhs = And((Exists("x", "id", p), Exists("x", "id", q)))
        rhs = Exists("x", "id", And((p, q)))
        self.assertEqual(
            smt.implies_conjunction_valid(schema, lhs, rhs).status, "COUNTEREXAMPLE"
        )

    def test_fixed_point_matches_explicit_game_with_demonic_outcomes(self):
        schema = Schema({}, {"Armed": (), "Bad": ()})
        idle = ToolSpec("idle", (), branches=(Branch("idle"),))
        arm = ToolSpec(
            "arm", (), branches=(Branch("arm", assign={"Armed": Assign((), Top())}),)
        )
        gamble = ToolSpec(
            "gamble",
            (),
            branches=(Branch("safe"), Branch("bad", assign={"Bad": Assign((), Top())})),
        )
        tick = ToolSpec(
            "tick",
            (),
            guard=Atom("Armed", ()),
            branches=(Branch("tick", assign={"Bad": Assign((), Top())}),),
            controllable=False,
        )
        domain = Domain("game", schema, (idle, arm, gamble, tick))
        problem = Problem(domain, Policy("safe", Not(Atom("Bad", ()))), ())
        results = []
        for enabled in ("0", "1"):
            with patch.dict(
                os.environ,
                {
                    "RELSHIELD_OPTIMIZE_ITERATION": enabled,
                    "RELSHIELD_SPLIT_CERTIFY": enabled,
                },
            ):
                result = iterate_fixpoint(
                    problem, default_certifiers(problem, 1000), max_iters=5
                )
            self.assertTrue(result.certified)
            results.append(result)
        self.assertTrue(smt.equivalent_valid(schema, results[0].W, results[1].W).proved)

        from relshield.semantics.concrete import Semantics, Call

        sem = Semantics(domain)
        states = [
            Instance.build(
                schema, {r: [()] for r, on in zip(("Armed", "Bad"), bits) if on}
            )
            for bits in itertools.product((False, True), repeat=2)
        ]
        win = {s for s in states if not s.holds("Bad", ())}
        while True:
            nxt = set()
            for state in win:
                cs = sem.enabled_controllable(state)
                us = sem.enabled_uncontrollable(state)
                if (
                    not cs
                    or any(all(t in win for t in sem.successors(state, a)) for a in cs)
                ) and all(t in win for u in us for t in sem.successors(state, u)):
                    nxt.add(state)
            if nxt == win:
                break
            win = nxt
        for state in states:
            W = results[1].W
            self.assertEqual(
                holds(state, W, {}, eval_domain_for_wp(domain, state, (), W)),
                state in win,
            )
            if state in win:
                permitted = {
                    a.tool
                    for a in sem.enabled_controllable(state)
                    if all(t in win for t in sem.successors(state, a))
                }
                self.assertEqual(permitted, {"idle"})

    def test_identity_fast_path_preserves_wp(self):
        schema = Schema({"id": Sort("id", GENERIC)}, {"P": ("id",)})
        idle = ToolSpec("idle", (), branches=(Branch("idle"),))
        domain = Domain("identity", schema, (idle,))
        from relshield.logic.relativise import explicit_adom
        from relshield.synthesis.wp import wp

        formula = explicit_adom(schema, Forall("x", "id", Atom("P", (Var("x"),))))
        old = wp(domain, idle, formula, identity_fast_path=False)
        new = wp(domain, idle, formula, identity_fast_path=True)
        self.assertTrue(smt.equivalent_valid(schema, old, new).proved)


if __name__ == "__main__":
    unittest.main()
