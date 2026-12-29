"""Pin the counterfactuals as well as checking that the Lean proof compiles."""
import itertools
import unittest
import search_boundaries as search


class ZipperTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = search.r20_certificates()

    def test_trace_enumeration(self):
        pairs = set()
        for n in range(1, 9):
            traces = [x for x in itertools.product("LR", repeat=n+1)
                      if all(a != b for a, b in zip(x, x[1:]))]
            self.assertEqual(len(traces), 2)
            if traces[0][:-1].count("L") == traces[1][:-1].count("L"):
                self.assertNotEqual(traces[0][-1], traces[1][-1])
                pairs.add(n)
        self.assertEqual(pairs, {2, 4, 6, 8})
        for row in (".left, .right, .left, .right", ".right, .left, .right, .left"):
            self.assertIn(f"candidate .yes .yes .no none [{row}] = true", self.text)

    def test_reset(self):
        self.assertIn("validRun none [.left, .right, .right, .left] = false", self.text)
        self.assertIn("validRun none [.left, .left] = false", self.text)

    def test_reference_and_continuity(self):
        for ref, a, b in [(29, "false", "true"), (31, "true", "false")]:
            self.assertIn(f"viaA 30 {ref} = {a}", self.text)
            self.assertIn(f"viaB 30 {ref} = {b}", self.text)
        self.assertIn("afterB (some .left) 30 29 = none", self.text)
        self.assertIn("afterB (some .left) 30 31 = some .left", self.text)

    def test_no_automatic_order(self):
        self.assertIn("active .no .unknown .no = .unknown", self.text)
        self.assertIn("active .no .no .yes = .yes", self.text)
        self.assertIn("active .no .no .no = .no", self.text)

    def test_distance_and_readiness(self):
        self.assertIn("nearer 5 6 = some .left", self.text)
        self.assertIn("inWindow 6 2 3 = true", self.text)
        self.assertIn("inWindow 7 2 3 = false", self.text)
        self.assertIn("inWindow 7 2 4 = true", self.text)
