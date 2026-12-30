"""Regression discovery and invocation after reorganizing tests."""

import contextlib
import importlib.util
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[2] / "Tests/run-tests.py"
spec = importlib.util.spec_from_file_location("run_tests", SCRIPT)
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


class RunnerTests(unittest.TestCase):
    def test_panic_fails_even_with_zero_exit(self):
        def fake_lean(*args, stdout, **kwargs):
            stdout.write("PANIC at Lean.Meta.whnfEasyCases: loose bvar in expression\n")
            return unittest.mock.Mock(wait=lambda **kwargs: 0)

        with tempfile.TemporaryDirectory() as folder, patch.object(runner.subprocess, "Popen", fake_lean):
            result = runner.run_test(runner.PROJECT / "Tests/Backend/ClauseTests.lean", Path(folder), 10, None)
        self.assertTrue(result["panicked"])
        self.assertFalse(result["passed"])

    def test_suites_partition_all_regressions(self):
        all_files = set(runner.regression_files("all"))
        certificates = set(runner.regression_files("certificates"))
        real = set(runner.regression_files("real"))
        self.assertEqual(all_files, certificates | real)
        self.assertFalse(certificates & real)
        self.assertEqual({p.name for p in real}, runner.REAL_PROVER_FILES)
        self.assertIn(runner.PROJECT / "Tests/Backend/ClauseTests.lean", certificates)
        self.assertIn(runner.PROJECT / "Examples/CentralSquaresExample.lean", real)
        self.assertIn(runner.PROJECT / "Tests/IR/PolymorphicDefinitionTests.lean", real)
        self.assertIn(runner.PROJECT / "Tests/IR/UniverseErasureTests.lean", real)
        self.assertFalse(any("Exploratory" in p.parts for p in all_files))
        tests = set((runner.PROJECT / "Tests").rglob("*.lean"))
        fixtures = set((runner.PROJECT / "Tests/testdata/fixed-premises").rglob("*.lean"))
        self.assertTrue(fixtures)
        self.assertEqual(all_files, (tests - fixtures) |
                         set((runner.PROJECT / "Examples").glob("*.lean")))

    def test_fixed_premise_kernel_success_requires_a_complete_checked_tactic(self):
        evaluator_spec = importlib.util.spec_from_file_location(
            "evaluate_premises", runner.PROJECT / "Tests/evaluate-premises.py")
        evaluator = importlib.util.module_from_spec(evaluator_spec)
        evaluator_spec.loader.exec_module(evaluator)
        complete = "FIXED_PREMISE_PROOF_COMPLETE\n"
        self.assertTrue(evaluator.kernel_success(0, "", complete))
        self.assertFalse(evaluator.kernel_success(0, "warning: declaration uses `sorry`", complete))
        self.assertFalse(evaluator.kernel_success(0, "", ""))
        self.assertFalse(evaluator.kernel_success(1, "", complete))
        self.assertFalse(evaluator.kernel_success(0, "", complete, timed_out=True))
        modes = list(evaluator.configurations(["current", "current"], set(), False, True))
        self.assertEqual(modes, [("current", set(), False), ("current", set(), True)])
        initial = ('TRANSLATION\t{"stage":"initial","input_sources":2,"translated_facts":1,'
                   '"rejected":[{"source":"dropped","reason":"unsupported"}]}\n')
        alignment = ('TRANSLATION\t{"stage":"alignment","input_sources":1,"translated_facts":1,'
                     '"rejected":[]}\n')
        initial_result, alignment_result = evaluator.translations(initial + alignment + complete)
        self.assertEqual(initial_result["input_sources"], 2)
        self.assertEqual(initial_result["rejected"], [{"source": "dropped", "reason": "unsupported"}])
        self.assertEqual(alignment_result["translated_facts"], 1)
        self.assertEqual(alignment_result["rejected"], [])

    def test_paths_and_unique_basenames_select_same_file(self):
        expected = runner.PROJECT / "Tests/Parser/VampireSyntaxTests.lean"
        self.assertEqual(runner.resolve_file("VampireSyntaxTests.lean"), expected)
        self.assertEqual(runner.resolve_file("Tests/Parser/VampireSyntaxTests.lean"), expected)
        self.assertEqual(runner.resolve_file("CentralSquaresExample.lean"),
                         runner.PROJECT / "Examples/CentralSquaresExample.lean")

    def test_explicit_selection_can_include_exploratory_examples(self):
        with tempfile.TemporaryDirectory() as temporary:
            project = Path(temporary)
            example = project / "Examples/Exploratory/FailingExample.lean"
            example.parent.mkdir(parents=True)
            example.touch()
            with patch.object(runner, "PROJECT", project):
                self.assertEqual(runner.resolve_file("FailingExample.lean"), example)
                self.assertNotIn(example, runner.regression_files("all"))

    def test_python_discovery_covers_included_regressions(self):
        modules = {test_id.split('.')[0] for test_id in runner.test_ids(runner.python_tests())}
        self.assertEqual(modules, {
            "test_run_tests", "test_benchmark_mathlib", "test_evaluate_premises", "test_clause_feedback",
            "test_analyze_saturations", "test_replay_certificates",
        })

    def test_invalid_paths_and_ambiguous_basenames_are_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            project = Path(temporary)
            for group in ("A", "B"):
                path = project / "Tests" / group / "SameTests.lean"
                path.parent.mkdir(parents=True)
                path.touch()
            with patch.object(runner, "PROJECT", project):
                for name in ("SameTests.lean", "Missing.lean", "../outside.lean"):
                    with self.subTest(name=name), self.assertRaises(ValueError):
                        runner.resolve_file(name)

    def test_invocation_keeps_project_cwd_and_separate_logs(self):
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary)
            path = runner.PROJECT / "Tests/Parser/VampireSyntaxTests.lean"
            with patch.object(runner.subprocess, "Popen") as popen:
                popen.return_value.wait.return_value = 0
                result = runner.run_test(path, output, 10, None)
            args, kwargs = popen.call_args
            command = args[0]
            # `lake lean` (native libraries), not `lake env lean` (interpreter).
            self.assertNotIn("env", command)
            self.assertIn("-KbuildVampire=false", command)
            self.assertIn("-Dweak.vampire.diskCache=false", command)
            self.assertEqual(command[command.index("lean") + 1], "Tests/Parser/VampireSyntaxTests.lean")
            self.assertEqual(command[command.index("lean") + 2], "--")
            self.assertEqual(kwargs["cwd"], runner.PROJECT)
            self.assertEqual(result["file"], "Tests/Parser/VampireSyntaxTests.lean")
            self.assertEqual(Path(result["log"]), output / "Tests/Parser/VampireSyntaxTests.log")
            self.assertTrue(result["passed"])

    def test_certificate_suite_does_not_require_a_prover(self):
        with tempfile.TemporaryDirectory() as temporary:
            argv = [str(SCRIPT), "VampireSyntaxTests.lean", "--vampire", "/missing/vampire",
                    "--output", temporary]
            with patch.object(sys, "argv", argv), patch.object(runner.shutil, "which", return_value=None), \
                 patch.object(runner, "run_test") as run, contextlib.redirect_stdout(io.StringIO()):
                run.return_value = {"file": "Tests/Parser/VampireSyntaxTests.lean",
                                    "passed": True, "seconds": 0}
                self.assertEqual(runner.main(), 0)
                self.assertIsNone(run.call_args.args[-1])

    def test_benchmark_invocation_enables_optional_dependencies(self):
        paths = [runner.PROJECT / "Tests/Frontend/MathlibHammerTests.lean",
                 runner.PROJECT / "Tests/Frontend/SourceNormalizationTests.lean"]
        with tempfile.TemporaryDirectory() as temporary:
            for path in paths:
                with self.subTest(path=path), patch.object(runner.subprocess, "Popen") as popen:
                    popen.return_value.wait.return_value = 0
                    runner.run_test(path, Path(temporary), 10, None)
                    command = popen.call_args.args[0]
                    self.assertIn("-Kmathlib=true", command)

    def test_python_suite_runs_without_lean_or_vampire(self):
        argv = [str(SCRIPT), "--suite", "python", "--vampire", "/missing/vampire"]
        with patch.object(sys, "argv", argv), patch.object(runner, "python_tests") as discover, \
             patch.object(runner.unittest, "TextTestRunner") as text_runner, \
             patch.object(runner, "run_test") as run, patch.object(runner.shutil, "which") as which:
            text_runner.return_value.run.return_value.wasSuccessful.return_value = True
            self.assertEqual(runner.main(), 0)
            text_runner.return_value.run.assert_called_once_with(discover.return_value)
            run.assert_not_called()
            which.assert_not_called()


if __name__ == "__main__":
    unittest.main()
