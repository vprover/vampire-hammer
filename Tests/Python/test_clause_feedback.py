"""End-to-end tests for the optional lake build vampireFeedback target."""

import json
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
    def run_prover(self, text, workers, enabled=True, *, aware=False, keys=None, selection=0):
        env = os.environ.copy()
        env["VAMPIRE_HAMMER_FEEDBACK"] = ("2" if aware else "1") if enabled else "0"
        env.pop("VAMPIRE_HAMMER_FEEDBACK_SYMBOLS", None)
        if keys is not None:
            env["VAMPIRE_HAMMER_FEEDBACK_SYMBOLS"] = keys
        args = [str(PROVER), "--input_syntax", "tptp", "--time_limit", "4d",
                "--unused_predicate_definition_removal", "off", "--selection", str(selection),
                "--avatar", "off", "--shuffle_input", "off"]
        if workers:
            args += ["--mode", "portfolio", "--cores", str(workers),
                     "--forced_options", "unused_predicate_definition_removal=off:"
                     f"selection={selection}:avatar=off:shuffle_input=off"]
        proc = subprocess.run(args, input=text, capture_output=True, text=True, env=env, timeout=15)
        self.assertIn(proc.returncode, {0, 1}, proc.stderr)
        return proc.stdout

    def sample(self, output, kind="CLAUSE"):
        version = 1 if kind == "CLAUSE" else 2
        self.assertEqual(output.count(f"% VH_FEEDBACK {version}\n"), 1, output[-1500:])
        entries = [(int(s), t) for s, t in re.findall(rf"^% VH_{kind} (\d+) (.+)$", output, re.M)]
        self.assertTrue(0 < len(entries) <= 8, output[-1500:])
        self.assertTrue(all(0 < score <= 300 for score, _ in entries))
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

    def test_model_separates_parent_and_unresolved_child(self):
        for workers in (0, 1, 3):
            with self.subTest(workers=workers):
                output = self.run_prover(PROBLEM, workers, aware=True)
                self.assertIn("SZS status Satisfiable", output)
                self.assertEqual([t for _, t in self.sample(output, "PRODUCTIVE")], ["~c3_goal(c0_x)"])
                self.assertEqual([t for _, t in self.sample(output, "UNRESOLVED")], ["~c2_link(c0_x)"])
                filtered = self.run_prover(PROBLEM, workers, aware=True, keys="c2_link c3_go")
                self.assertNotIn("% VH_PRODUCTIVE", filtered)
                self.assertEqual(len(self.sample(filtered, "UNRESOLVED")), 1)
                empty = self.run_prover(PROBLEM, workers, aware=True, keys="c2_link_extra c3_go")
                self.assertIn("% VH_FEEDBACK 2\n", empty)
                self.assertNotIn("% VH_PRODUCTIVE", empty)
                self.assertNotIn("% VH_UNRESOLVED", empty)

    def test_termination_aware_timeout_and_giveup(self):
        for workers in (0, 1, 3):
            with self.subTest(workers=workers):
                output = self.run_prover(DIVERGING, workers, aware=True)
                self.assertRegex(output, r"SZS status Timeout|Termination reason: Time limit")
                for kind in ("PRODUCTIVE", "UNRESOLVED"):
                    self.assertTrue(all("c0_start" in t for _, t in self.sample(output, kind)))
        # All matching clauses have the same lookup key in this query.
        grouped = self.run_prover(DIVERGING, 1, aware=True, keys="c1_pred")
        for kind in ("PRODUCTIVE", "UNRESOLVED"):
            self.assertEqual(len(self.sample(grouped, kind)), 1)
        # An incomplete selection rule forces GaveUp on the same input.
        output = self.run_prover(PROBLEM, 0, aware=True, selection=1002)
        self.assertIn("SZS status GaveUp", output)
        self.assertTrue(self.sample(output, "UNRESOLVED"))

    def test_no_feedback_on_success_or_when_disabled(self):
        for workers in (0, 1, 3):
            with self.subTest(workers=workers):
                proved = self.run_prover(PROBLEM + BRIDGE, workers)
                self.assertIn("SZS status Unsatisfiable", proved)
                self.assertNotIn("VH_", proved)
                self.assertNotIn("VH_", self.run_prover(PROBLEM + BRIDGE, workers, aware=True))
                self.assertNotIn("VH_", self.run_prover(PROBLEM, workers, enabled=False))

    def test_checked_retry(self):
        for aware, giveup in ((False, False), (True, False), (True, True)):
            with self.subTest(termination_aware=aware, giveup=giveup):
                self.check_retry(aware, giveup)

    def check_retry(self, aware, giveup):
        with tempfile.TemporaryDirectory() as work:
            timing = Path(work) / "timing.log"
            # Use an incomplete standalone strategy to exercise GaveUp and
            # still produce the missing reverse obligation before saturation.
            extra = ["-Dweak.vampire.use_portfolio=false",
                     "-Dweak.vampire.irOptions=--forward_literal_rewriting on"] if giveup else []
            proc = subprocess.run(
                ["lake", "-R", "-KbuildVampire=false", "lean",
                 "Examples/Experiments/ClauseFeedback.lean", "--", "-j1",
                 f"-Dweak.vampire.terminationAwareFeedback={str(aware).lower()}",
                 f"-Dweak.vampire.outputPath={work}/query.p", *extra],
                cwd=ROOT, capture_output=True, text=True, timeout=150,
                env=dict(os.environ, VAMPIRE_TIMING_LOG=str(timing)),
            )
            self.assertEqual(proc.returncode, 0, proc.stdout[-2000:] + proc.stderr[-1000:])
            self.assertNotIn("sorryAx", proc.stdout)
            samples = [json.loads(line.split("\t", 1)[1]) for line in timing.read_text().splitlines()
                       if line.startswith("FEEDBACK\t")]
            self.assertEqual([s["status"] for s in samples],
                             ["GaveUp" if giveup else "Satisfiable", "Timeout"])
            for sample in samples:
                self.assertEqual(sample["strategy"], "termination" if aware else "current")
                self.assertEqual(sample["protocol"], 2 if aware else 1)
                self.assertGreater(sample["keys"], 0)
                if aware:
                    self.assertEqual(sample["clues"], sample["productive"] + sample["unresolved"])
                    self.assertGreater(sample["unresolved"], 0)
                    if sample["status"] == "Timeout":
                        self.assertGreater(sample["productive"], 0)
            probes = list(Path(work).glob("query.feedback-*.p"))
            self.assertTrue(probes)
            unproved = [p for p in probes if "VH_FEEDBACK" in Path(f"{p}.out").read_text()]
            self.assertTrue(unproved)
            # Discovery may unfold reverse and retrieve the reverseAux law.
            # Check the proof dependency as well as the (truncated) TPTP label.
            used = next(line for line in proc.stdout.splitlines()
                        if line.startswith("Feedback used by the checked proof:"))
            laws = ("reverse_reverse", "reverse_eq_iff", "reverseAux_reverseAux_nil")
            labels = [law[:24] for law in laws if f"@List.{law}" in used]
            self.assertTrue(labels, used)
            self.assertFalse(any(law[:24] in p.read_text() for p in unproved for law in laws))
            self.assertTrue(any(any(label in p.read_text() for label in labels) and
                                "SZS status Unsatisfiable" in Path(f"{p}.out").read_text()
                                for p in Path(work).glob("query.*.p") if p not in probes))
            self.assertTrue(any("SZS status Unsatisfiable" in Path(f"{p}.out").read_text()
                                for p in probes))
            self.assertTrue(any(re.search(r"SZS status Timeout|Termination reason: Time limit",
                                          Path(f"{p}.out").read_text())
                                and "reachable" in p.read_text() for p in unproved))
            self.assertTrue(any("reachableLeft" in p.read_text()
                                for p in Path(work).glob("query.*.p") if p not in probes))


if __name__ == "__main__":
    unittest.main()
