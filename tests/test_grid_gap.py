"""Regression tests for the independent framed-grid checks."""
from itertools import product
import unittest

from scripts import verify_grid_gap as gap


class GridGapTests(unittest.TestCase):
    def test_transition_closure_and_negative_control(self):
        a = gap.automaton()
        self.assertEqual((a["tiles"], a["states"], a["terminal_states"]), (48,198,56))
        self.assertEqual(a["bad_terminal_states"], 0)
        b = gap.automaton(False)
        self.assertGreater(b["bad_terminal_states"], 0)
        self.assertIsNotNone(b["witness"])

    def test_tiny_grids(self):
        self.assertEqual(gap.tiny(3,3)["full"], 504)
        self.assertEqual(gap.tiny(4,4)["minimal_by_size"], {4:8,8:8})

    def test_direct_search_against_literal_assignments(self):
        """No reused neighbor table for the exhaustive oracle on the two-by-three."""
        adj, base = gap.graph(2,3)
        full = [a for a in product((1,3,4), repeat=6)
                if all(a[i] != a[j] for i,j in
                       ((0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)))]
        for v in product((0,1,3), repeat=6):
            pins = {i:c for i,c in enumerate(v) if c}
            expected = sum(all(a[i] == c for i,c in pins.items()) for a in full)
            self.assertEqual(gap.count(adj, base, pins)[0], expected)
        self.assertEqual(gap.count(adj,base,{0:2})[0], 0)

    def test_mixed_bridge_and_symmetry(self):
        m,n = 10,12
        adj, domains = gap.graph(m,n)
        pins = gap.comb(m,4,5)
        self.assertEqual(len(pins), 74)
        rotated = {(i%n)*m + (m-1-i//n): (4 if c == 3 else 1) for i,c in pins.items()}
        for graph, allowed, fixed in [(adj,domains,pins), (*gap.graph(n,m),rotated)]:
            self.assertEqual(gap.count(graph,allowed,fixed)[0],0)
            counts = [gap.count(graph,allowed,fixed,i)[0] for i in fixed]
            self.assertEqual(sorted(counts), [1]*26 + [2]*42 + [7]*6)

    def test_dominating_instances_and_bounds(self):
        for k in range(3,8):
            for m in (3*k, 3*k+1, 6*k+1):
                self.assertEqual(gap.cds(m,k), k*m+k)
        self.assertEqual(gap.arithmetic(),94*94)


if __name__ == "__main__":
    unittest.main()
