"""Test semantics."""

from pathlib import Path
import sys, unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "relshield/src"))
from relshield.logic.formula import Atom, Not, Top
from relshield.logic.instance import Schema, Instance
from relshield.spec.domain import Assign, Branch, ToolSpec, Domain, Policy, Problem
from relshield.semantics.concrete import Call
from relshield.synthesis.pipeline import synthesize


class ShieldSemantics(unittest.TestCase):
    def test_blocks_future_loss(self):
        schema = Schema(sorts={}, relations={"Armed": (), "Bad": ()})
        idle = ToolSpec("idle", (), branches=(Branch("idle"),))
        arm = ToolSpec(
            "arm", (), branches=(Branch("arm", assign={"Armed": Assign((), Top())}),)
        )
        tick = ToolSpec(
            "tick",
            (),
            guard=Atom("Armed", ()),
            branches=(Branch("tick", assign={"Bad": Assign((), Top())}),),
            controllable=False,
        )
        initial = Instance.build(schema, {})
        problem = Problem(
            Domain("test", schema, (idle, arm, tick)),
            Policy("safe", Not(Atom("Bad", ()))),
            (initial,),
        )
        for budget, route in ((6, "GLOBAL_SYMBOLIC"), (0, "FINITE_CERTIFIED")):
            with self.subTest(route=route):
                shield, report = synthesize(
                    problem,
                    max_iters=budget,
                    smt_timeout_ms=2000,
                    measure_deployment=False,
                    measurement_population=False,
                )
                self.assertTrue(report.exact_interface_certified)
                self.assertEqual(report.synthesis_route, route)
                self.assertTrue(shield.is_winning(initial))
                self.assertTrue(shield.is_permitted(initial, Call("idle", ())))
                self.assertFalse(shield.is_permitted(initial, Call("arm", ())))

    def test_all_outcomes_must_be_safe(self):
        schema = Schema(sorts={}, relations={"Bad": ()})
        choice = ToolSpec(
            "choice",
            (),
            branches=(Branch("safe"), Branch("bad", assign={"Bad": Assign((), Top())})),
        )
        idle = ToolSpec("idle", (), branches=(Branch("idle"),))
        initial = Instance.build(schema, {})
        problem = Problem(
            Domain("test", schema, (idle, choice)),
            Policy("safe", Not(Atom("Bad", ()))),
            (initial,),
        )
        shield, report = synthesize(
            problem,
            smt_timeout_ms=2000,
            measure_deployment=False,
            measurement_population=False,
        )
        self.assertTrue(report.exact_interface_certified)
        self.assertFalse(shield.is_permitted(initial, Call("choice", ())))
        self.assertTrue(shield.is_permitted(initial, Call("idle", ())))


if __name__ == "__main__":
    unittest.main()
