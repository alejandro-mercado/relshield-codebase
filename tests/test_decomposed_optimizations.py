"""Test decomposed optimizations."""

from pathlib import Path
import os, sys, unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "relshield/src"))
from relshield.logic.formula import (
    Atom,
    Var,
    Top,
    Not,
    Forall,
    Exists,
    conj,
    implies,
    size,
)
from relshield.logic.instance import Schema, Sort, GENERIC, Instance
from relshield.logic.simplify import simplify
from relshield.spec.domain import Domain, Policy, Problem, ToolSpec, Branch, Assign
from relshield.synthesis.pipeline import normalise
from relshield.synthesis.decomposed import DecomposedK1
from relshield.synthesis.proof_opt import reduce_adom
from relshield.synthesis.wp import all_calls_keep
from relshield.synthesis import smt


class DecomposedOptimizationChecks(unittest.TestCase):
    def setUp(self):
        self.env = patch.dict(
            os.environ,
            {
                "RELSHIELD_DECOMPOSED_PROOFS": "1",
                "RELSHIELD_SMT_WALL_MS": "1500",
                "RELSHIELD_SMT_MEMORY_MB": "384",
            },
        )
        self.env.start()
        self.addCleanup(self.env.stop)

    def test_adom_reduction_and_original_wp_agree_for_creation_and_deletion(self):
        s = Schema({"id": Sort("id", GENERIC)}, {"P": ("id",), "Q": ("id",)})
        x = Var("x")

        from relshield.logic.formula import disj, Eq, Bot

        create = ToolSpec(
            "create",
            (),
            branches=(
                Branch(
                    "add",
                    fresh=(("x", "id"),),
                    assign={
                        r: Assign(("u",), disj(Atom(r, (Var("u"),)), Eq(Var("u"), x)))
                        for r in ("P", "Q")
                    },
                ),
            ),
        )
        delete = ToolSpec(
            "delete", (), branches=(Branch("del", assign={"P": Assign(("u",), Bot())}),)
        )
        p = normalise(
            Problem(
                Domain("guarded", s, (create, delete)),
                Policy(
                    "safe", Forall("x", "id", implies(Atom("P", (x,)), Atom("Q", (x,))))
                ),
                (),
            )
        )
        reduced, status = reduce_adom(p.domain, p.policy.psi)
        self.assertEqual(status, "PROVED")
        self.assertLess(size(reduced), size(p.policy.psi))
        self.assertTrue(smt.equivalent_valid(s, p.policy.psi, reduced, 1000).proved)
        for tool in p.domain.tools:
            old = all_calls_keep(p.domain, p.policy.psi, [tool])
            new = all_calls_keep(p.domain, reduced, [tool])
            self.assertTrue(smt.equivalent_valid(s, old, new, 1000).proved)

    def test_domain_guards_are_kept_when_empty_active_domain_matters(self):
        s = Schema({"id": Sort("id", GENERIC)}, {"P": ("id",), "Q": ("id",)})
        for formula in (
            Forall("x", "id", Atom("P", (Var("x"),))),
            Exists("x", "id", Top()),
        ):
            p = normalise(Problem(Domain("empty", s, ()), Policy("safe", formula), ()))
            reduced, status = reduce_adom(p.domain, p.policy.psi)
            self.assertNotEqual(status, "PROVED")
            self.assertEqual(reduced, p.policy.psi)

    def test_failed_or_unknown_equivalence_never_changes_formula(self):
        s = Schema({"id": Sort("id", GENERIC)}, {"P": ("id",)})
        p = normalise(
            Problem(
                Domain("unknown", s, ()),
                Policy("safe", Forall("x", "id", Atom("P", (Var("x"),)))),
                (),
            )
        )
        with patch.object(smt, "implies_valid", return_value=smt.SmtResult("UNKNOWN")):
            out, _ = reduce_adom(p.domain, p.policy.psi)
        self.assertEqual(out, p.policy.psi)

    def test_all_nondeterministic_outcomes_are_required(self):
        s = Schema({}, {"Bad": ()})
        gamble = ToolSpec(
            "gamble",
            (),
            branches=(Branch("good"), Branch("bad", assign={"Bad": Assign((), Top())})),
        )
        p = Problem(
            Domain("unsafe", s, (gamble,)), Policy("safe", Not(Atom("Bad", ()))), ()
        )
        d = DecomposedK1(p, (), 1000, lambda: (0, 0, []), wall_s=5)
        self.assertFalse(d(simplify(p.policy.psi), p.policy.psi)[0])

    def test_uncontrollable_loss_cannot_be_hidden_by_a_safe_witness(self):
        s = Schema({}, {"Bad": ()})
        idle = ToolSpec("idle", (), branches=(Branch("idle"),))
        tick = ToolSpec(
            "tick",
            (),
            branches=(Branch("bad", assign={"Bad": Assign((), Top())}),),
            controllable=False,
        )
        p = Problem(
            Domain("env", s, (idle, tick)), Policy("safe", Not(Atom("Bad", ()))), ()
        )
        d = DecomposedK1(p, (), 1000, lambda: (0, 0, []), wall_s=5)
        ok, _, detail = d(simplify(p.policy.psi), p.policy.psi)
        self.assertFalse(ok)
        self.assertIn("COUNTEREXAMPLE", detail)

    def test_integrity_scope_requires_initial_base_case(self):
        s = Schema({}, {"Bad": (), "Ready": ()})
        ready = Atom("Ready", ())
        bad = ToolSpec(
            "bad", (), branches=(Branch("bad", assign={"Bad": Assign((), Top())}),)
        )
        safe = ToolSpec("safe", (), guard=ready, branches=(Branch("safe"),))
        p = Problem(
            Domain("ic", s, (bad, safe), integrity=(ready,)),
            Policy("safe", Not(Atom("Bad", ()))),
            (),
        )
        for count, expected in ((1, True), (0, False)):
            d = DecomposedK1(p, (ready,), 1000, lambda: (count, 1, []), wall_s=8)
            self.assertEqual(d(simplify(p.policy.psi), p.policy.psi)[0], expected)
            if expected:
                self.assertTrue(d.record["assume_ics"])

    def test_preprocessing_keeps_existential_witness_correlation(self):
        s = Schema({"id": Sort("id", GENERIC)}, {"P": ("id",), "Q": ("id",)})
        p, q = Atom("P", (Var("x"),)), Atom("Q", (Var("x"),))
        lhs = conj(Exists("x", "id", p), Exists("x", "id", q))
        rhs = Exists("x", "id", conj(p, q))
        r = smt.implies_valid(s, lhs, rhs, 1000, preprocess=True, wall_ms=1000)
        self.assertEqual(r.status, "COUNTEREXAMPLE")

    def test_witness_after_six_candidates_is_considered(self):
        from relshield.logic.formula import Bot

        s = Schema({}, {"Bad": ()})
        bad = ToolSpec(
            "bad", (), branches=(Branch("bad", assign={"Bad": Assign((), Top())}),)
        )
        disabled = tuple(
            ToolSpec(f"disabled{i}", (), guard=Bot(), branches=(Branch("frame"),))
            for i in range(7)
        )
        safe = ToolSpec("safe", (), branches=(Branch("frame"),))
        p = Problem(
            Domain("many", s, (bad, *disabled, safe)),
            Policy("safe", Not(Atom("Bad", ()))),
            (),
        )
        d = DecomposedK1(p, (), 1000, lambda: (0, 0, []), wall_s=8)
        self.assertTrue(d(simplify(p.policy.psi), p.policy.psi)[0])
        self.assertEqual(d.record["witnesses"]["bad"], "safe")

    def test_expired_deadline_is_not_swallowed_as_solver_unknown(self):
        import time

        s = Schema({}, {})
        with patch.object(smt, "DEADLINE", time.monotonic() - 1):
            with self.assertRaises(smt.BudgetExceeded):
                smt.implies_valid(s, Top(), Top(), 1000)

    def test_integrity_reduction_keeps_original_constraints_and_rejects_noninductive_ones(
        self,
    ):
        from relshield.synthesis.pipeline import inductive_integrity
        from relshield.logic.formula import Bot

        s = Schema({"id": Sort("id", GENERIC)}, {"Cat": ("id",)})
        ic = Exists("x", "id", Atom("Cat", (Var("x"),)))
        for deletes, expected in ((False, 1), (True, 0)):
            tool = ToolSpec(
                "step",
                (),
                branches=(
                    Branch(
                        "step", assign={"Cat": Assign(("x",), Bot())} if deletes else {}
                    ),
                ),
            )
            p = normalise(
                Problem(
                    Domain("catalogue", s, (tool,), integrity=(ic,)),
                    Policy("safe", Top()),
                    (),
                )
            )
            proved, _ = inductive_integrity(p, 1000)
            self.assertEqual(len(proved), expected)
            if expected:
                self.assertEqual(proved[0], p.domain.integrity[0])


if __name__ == "__main__":
    unittest.main()
