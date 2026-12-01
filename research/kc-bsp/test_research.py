"""Focused checks for instrumentation and the dependency sensitivity model."""
import unittest
from pathlib import Path

from graph import analyze, predecessors, simulate
from trace_kc import Trace, kc, run

FIXTURE = """
(define (ind x) (+ x 1))
(define-memo (twice x) (* x 2))
(define (memo-pair x) (+ (twice x) (twice x)))
(define (independent x) (+ (ind x) (ind x)))
(define (unused x) (let y (ind x) (ind 0)))
(define (capture x) (let f (lambda (y) (+ x y)) (call f 9)))
(define (bad x) (+ (div 1 0) (ind x)))
"""


class ResearchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "test.kc"
            source.write_text(FIXTURE)
            cls.program = kc.load_program([source])

    def check_trace(self, name, fuel=100):
        trace = Trace(100)
        expected = kc.run(self.program, name, [4], fuel)
        self.assertEqual(run(self.program, name, [4], fuel, trace), expected)
        return trace

    def test_memo_hit_waits_for_producer(self):
        trace = self.check_trace("memo-pair", fuel=3)
        hit, = [node for node in trace.nodes if node[0] == "hit:twice"]
        self.assertEqual(trace.nodes[hit[3]][0], "prim:*")
        self.assertEqual(trace.repeated["repeated"], 1)
        self.check_trace("memo-pair", fuel=2)

    def test_fault_and_capture(self):
        for name in ("capture", "bad"):
            for fuel in (0, 1, 100):
                self.check_trace(name, fuel)

    def test_width_and_let_sensitivity(self):
        nodes = self.check_trace("independent").nodes
        flow = list(predecessors(nodes, "flow"))
        facts = analyze(nodes, flow)
        self.assertEqual(facts["peak_width"], 4)
        self.assertEqual(simulate(flow, 1000, 0)["waves"], facts["span"])
        self.assertEqual(simulate(flow, 1, 0)["waves"], facts["work"])
        self.assertEqual(simulate(flow, 1000, 1)["time"], 2 * facts["span"] - 1)
        nodes = self.check_trace("unused").nodes
        span = lambda model: analyze(nodes, list(predecessors(nodes, model)))["span"]
        self.assertLess(span("relaxed-let"), span("flow"))

    def test_live_slots_through_last_use(self):
        nodes = [("int", -1, (), -1, 2), ("int", -1, (), -1, 3),
                 ("prim", -1, (0, 1), -1, 4), ("int", -1, (), -1, 2)]
        self.assertEqual(analyze(nodes, list(predecessors(nodes, "flow")))["peak_live_shallow_slots"], 9)


if __name__ == "__main__":
    unittest.main()
