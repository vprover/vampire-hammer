"""Offline checks for the archived saturation analysis."""

import importlib.util
import io
import json
from pathlib import Path
import tarfile
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "analyze-saturations.py"
SPEC = importlib.util.spec_from_file_location("analyze_saturations", SCRIPT)
audit = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(audit)

START = "% szs output start Saturation.\n"
END = "% SZS output end Saturation.\n"
GOAL = "cnf(u4,negated_conjecture,\n  c1_f(X0) != c2_f(X0)).\n"
AXIOM = "cnf(u7,axiom,\n  c2_f(X0) = c3_a).\n"
ALIASED = ("cnf(u1,negated_conjecture,sF1 != sF2).\n"
           "cnf(u2,axiom,c3_f(sF0) = sF1).\n")


class SaturationTests(unittest.TestCase):
    def test_only_complete_blocks_and_exact_tokens(self):
        text = GOAL + END + START + AXIOM + END + START + GOAL
        self.assertEqual(len(list(audit.blocks(text))), 1)
        self.assertFalse(list(audit.features(next(audit.blocks(text)))))
        disguised = "cnf(u2,negated_conjecture,\n  sK0 != xc4_f(t1_type,$c2_f)).\n"
        self.assertEqual(list(audit.features(disguised)), ["goal_clause"])

    def test_flags_are_local_to_a_single_rendering(self):
        seen = set(audit.features(GOAL + AXIOM))
        self.assertIn("shared_with_axiom", seen)
        self.assertIn("absent_from_axioms", seen)
        self.assertIn("negative_unit_multiple_tokens", seen)
        self.assertNotIn("shared_with_axiom", audit.features(GOAL))
        disjunction = GOAL.replace("c1_f", "~c1_p(X0) | c1_f")
        self.assertNotIn("short_unit", audit.features(disjunction))
        wide = GOAL.replace("c1_f", "~c1_p(X0) | " * 4 + "c1_f")
        self.assertNotIn("short_clause", audit.features(wide))

    def test_bounded_ground_aliases(self):
        naming = "cnf(u3,axiom,c4_g(t2_T(c5_x)) = sF0).\n"
        direct = "cnf(u4,negated_conjecture,c3_f(X0)).\n"
        self.assertEqual(set(audit.features(ALIASED)), {"goal_clause", "alias_new_token"})
        self.assertNotIn("alias_new_token", audit.features(direct + ALIASED))
        self.assertIn("alias_new_token", audit.features(naming + direct + ALIASED))
        for bad in ["c4_g(X0)", "c4_g(sK0)", "c4_g(c5_x) | c2_p(c5_x)", "c4_g(c5_x"]:
            malformed = naming.replace("c4_g(t2_T(c5_x))", bad)
            self.assertNotIn("alias_new_token", audit.features(malformed + direct + ALIASED))
        for unrelated in ["sF10", "xsF1", "$sF1", "c4_f | " * 4 + "sF1"]:
            self.assertNotIn("alias_new_token", audit.features(ALIASED.replace("sF1", unrelated, 1)))
        self.assertNotIn("alias_new_token", audit.features(naming * 32 + ALIASED))

    def test_repeated_queries_runs_and_excluded_labels(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "stdout.tgz"
            with tarfile.open(path, "w:gz") as archive:
                for name, module, body in [("a", "One", GOAL), ("b", "Two", AXIOM),
                                           ("c", "Two", ALIASED), ("d", "Three", GOAL)]:
                    model = dict(szs_status="Satisfiable", stdout_tail=START + body + END)
                    queries = [model, model, dict(model, stdout_tail=None),
                               dict(model, szs_status="Timeout", stdout_tail=START + GOAL + END)]
                    if name == "d":
                        queries[0] = dict(model, stdout_tail=START + ALIASED + END)
                    result = json.dumps(dict(name=name, query_details=queries))
                    log = (f"% benchmark\tmodule\tMathlib.{module}.Basic\n"
                           f"HAMMER-RESULT: {result}\n").encode()
                    entry = tarfile.TarInfo(f"{name}.log")
                    entry.size = len(log)
                    archive.addfile(entry, io.BytesIO(log))
            tsv = Path(work) / "comparison.tsv"
            tsv.write_text("theorem\teligible\tlatest\na\tTrue\ttrue\nb\tTrue\tunknown\n"
                           "c\tFalse\ttrue\nd\tTrue\tERROR (sorry)\n")
            result = audit.analyze([path, path], tsv)
            self.assertEqual(result["coverage"]["missing_tails"], 8)
            self.assertEqual(result["coverage"]["complete_blocks"], 16)
            all_rows = result["features"]["all"]
            self.assertEqual(all_rows["theorems"], 4)
            self.assertEqual(all_rows["comparison"], dict(true=1, unknown=1, excluded=2))
            self.assertEqual(result["features"]["first_short_clause"]["theorems"], 1)
            for key, total in [("short_clause", 2), ("goal_token", 2), ("alias_new_token", 2),
                               ("short_with_aliases", 3), ("alias_only", 1)]:
                self.assertEqual(result["features"][key]["theorems"], total, key)
            short = result["features"]["short_negative_unit"]
            self.assertEqual(short["domains"], 2)
            self.assertEqual(short["leave_one_domain_out"], [1 / 3, 1])


if __name__ == "__main__":
    unittest.main()
