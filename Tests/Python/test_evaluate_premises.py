import importlib.util
import subprocess
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock, patch


SCRIPT = Path(__file__).resolve().parents[2] / "Tests/evaluate-premises.py"
SPEC = importlib.util.spec_from_file_location("evaluate_premises", SCRIPT)
evaluator = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(evaluator)


class StageTimingTests(unittest.TestCase):
    def test_focused_ablations_keep_focused_search_enabled(self):
        for feature in ("irStagedExport", "irProofSelectorProjection",
                        "irSaturationRefinement", "irFocusedSpecialization", "irPlanRetry"):
            with self.subTest(feature=feature), tempfile.TemporaryDirectory() as temp:
                options = {"vampire.focusedSearch", f"vampire.{feature}"}
                process = Mock(returncode=0)
                with patch.object(evaluator.subprocess, "Popen", return_value=process) as start:
                    report = evaluator.evaluate(
                        Path("Case.lean"), Path(temp), ["lean"], "worklist", {feature},
                        False, 10, 4, options, focused_search=True,
                    )
                command = start.call_args.args[0]
                self.assertIn("-Dvampire.focusedSearch=true", command)
                self.assertIn(f"-Dvampire.{feature}=false", command)
                self.assertTrue(report["focused_search"])
                self.assertFalse(report["features"][feature])

    def test_wall_timeout_reports_open_stages_across_routes(self):
        timing = (
            "STAGE\tENTER\texport\twide\t0\n"
            "STAGE\tENTER\ttranslation\twide\t1\n"
            "STAGE\tENTER\ttranslation\twide\t2\n"
            "STAGE\tENTER\tsearch\tfocused\t3\n"
            "STAGE\tLEAVE\ttranslation\twide\t1\n"
            "PHASE\ttranslation\twide\t25\n"
            "STAGE\tLEAVE\tsearch\tfocused\t3"
        )
        self.assertEqual(evaluator.active_stages(timing), [
            {"stage": "export", "route": "wide"},
            {"stage": "translation", "route": "wide"},
            {"stage": "search", "route": "focused"},
        ])

    def test_incomplete_phase_and_legacy_log(self):
        timing = "PHASE\trendering\twide\t23\nPHASE\tsearch\twide\t"
        self.assertEqual(evaluator.timed_phases(timing), [
            {"stage": "rendering", "route": "wide", "milliseconds": 23},
        ])
        self.assertEqual(evaluator.active_stages(timing), [])

    def test_report_only_includes_open_stages_for_wall_timeout(self):
        for timed_out in (False, True):
            with self.subTest(timed_out=timed_out), tempfile.TemporaryDirectory() as temp:
                case = Path("Case.lean")
                process = Mock(returncode=-9 if timed_out else 1, pid=123)
                process.wait.side_effect = (
                    [subprocess.TimeoutExpired("lean", 1), -9] if timed_out else [1]
                )

                def start_process(_command, *, env, **_kwargs):
                    Path(env["VAMPIRE_TIMING_LOG"]).write_text("STAGE\tENTER\trendering\twide\t0\n")
                    return process

                with patch.object(evaluator.subprocess, "Popen", side_effect=start_process) as mock:
                    with patch.object(evaluator.os, "killpg"):
                        report = evaluator.evaluate(
                            case, Path(temp), ["lean"], "worklist", set(), False, 1, 1, set()
                        )
                    mock.assert_called_once()
                if timed_out:
                    self.assertEqual(report["active_stages_at_timeout"], [
                        {"stage": "rendering", "route": "wide"},
                    ])
                else:
                    self.assertNotIn("active_stages_at_timeout", report)
