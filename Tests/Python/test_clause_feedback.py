"""End-to-end tests for the optional lake build vampireFeedback target."""

import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PROVER = ROOT / ".lake/vampire/feedback-build/vampire"
PROBLEM = """\
fof(seed,axiom,c1_seed(c0_x)).
fof(step,axiom,![X] : (c2_link(X) => c3_goal(X))).
fof(goal,negated_conjecture,~c3_goal(c0_x)).
"""
BRIDGE = "fof(bridge,axiom,![X] : (c1_seed(X) => c2_link(X))).\n"
# Resolution from the negative goal keeps producing larger terms.
DIVERGING = """\
fof(left,axiom, ![X] : (c1_pred(c2_left(X)) => c1_pred(X))).
fof(right,axiom, ![X] : (c1_pred(c3_right(X)) => c1_pred(X))).
fof(seed,axiom,c1_pred(c4_end)).
fof(goal,negated_conjecture,~c1_pred(c0_start)).
"""


@unittest.skipUnless(PROVER.is_file(), "build the optional vampireFeedback target first")
class FeedbackTests(unittest.TestCase):
    def run_prover(self, text, workers, enabled=True):
        env = os.environ.copy()
        env["VAMPIRE_HAMMER_FEEDBACK"] = "1" if enabled else "0"
        args = [str(PROVER), "--input_syntax", "tptp", "--time_limit", "4d",
                "--unused_predicate_definition_removal", "off", "--selection", "0",
                "--avatar", "off", "--shuffle_input", "off"]
        if workers:
            args += ["--mode", "portfolio", "--cores", str(workers),
                     "--forced_options", "unused_predicate_definition_removal=off:"
                     "selection=0:avatar=off:shuffle_input=off"]
        proc = subprocess.run(args, input=text, capture_output=True, text=True, env=env, timeout=15)
        self.assertIn(proc.returncode, {0, 1}, proc.stderr)
        return proc.stdout

    def sample(self, output):
        self.assertEqual(output.count("% VH_FEEDBACK 1\n"), 1, output[-1500:])
        entries = [(int(s), t) for s, t in re.findall(r"^% VH_CLAUSE (\d+) (.+)$", output, re.M)]
        self.assertTrue(0 < len(entries) <= 8, output[-1500:])
        self.assertEqual(len({t for _, t in entries}), len(entries))
        self.assertEqual(entries, sorted(entries, key=lambda x: -x[0]))
        return entries

    def test_goal_consequence_outranks_input_and_ignores_axioms(self):
        for workers in (0, 1, 3):
            with self.subTest(workers=workers):
                output = self.run_prover(PROBLEM, workers)
                self.assertIn("SZS status Satisfiable", output)
                clues = self.sample(output)
                self.assertEqual(clues[0][1], "~c2_link(c0_x)")
                self.assertGreater(clues[0][0], clues[-1][0])
                self.assertFalse(any("seed" in text for _, text in clues))

    def test_timeout_keeps_a_bounded_sample(self):
        for workers in (0, 1, 3):
            with self.subTest(workers=workers):
                output = self.run_prover(DIVERGING, workers)
                self.assertRegex(output, r"SZS status Timeout|Termination reason: Time limit")
                self.assertTrue(any("c0_start" in t for _, t in self.sample(output)))

    def test_no_feedback_on_success_or_when_disabled(self):
        for workers in (0, 1, 3):
            with self.subTest(workers=workers):
                proved = self.run_prover(PROBLEM + BRIDGE, workers)
                self.assertIn("SZS status Unsatisfiable", proved)
                self.assertNotIn("VH_", proved)
                self.assertNotIn("VH_", self.run_prover(PROBLEM, workers, enabled=False))

    def test_checked_retry(self):
        with tempfile.TemporaryDirectory() as work:
            proc = subprocess.run(
                ["lake", "-R", "-KbuildVampire=false", "lean",
                 "Examples/Experiments/ClauseFeedback.lean", "--", "-j1",
                 f"-Dweak.vampire.outputPath={work}/query.p"],
                cwd=ROOT, capture_output=True, text=True, timeout=150,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout[-2000:] + proc.stderr[-1000:])
            self.assertNotIn("sorryAx", proc.stdout)
            probes = list(Path(work).glob("query.feedback-*.p"))
            self.assertTrue(probes)
            unproved = [p for p in probes if "VH_CLAUSE" in Path(f"{p}.out").read_text()]
            self.assertTrue(unproved)
            self.assertFalse(any("reverse_reverse" in p.read_text() for p in unproved))
            self.assertTrue(any("reverse_reverse" in p.read_text() and
                                "SZS status Unsatisfiable" in Path(f"{p}.out").read_text()
                                for p in Path(work).glob("query.*.p") if p not in probes))
            self.assertTrue(any("SZS status Unsatisfiable" in Path(f"{p}.out").read_text()
                                for p in probes))
            self.assertTrue(any("SZS status Timeout" in Path(f"{p}.out").read_text()
                                and "reachable" in p.read_text() for p in unproved))
            self.assertTrue(any("reachableLeft" in p.read_text()
                                for p in Path(work).glob("query.*.p") if p not in probes))


if __name__ == "__main__":
    unittest.main()
