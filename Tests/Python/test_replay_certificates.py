"""Exercise the actual TryThis replacement across fresh Lean processes."""

import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PROVER = Path(os.environ.get("VAMPIRE_BIN", ROOT / ".lake/vampire/build/vampire")).resolve()

SOURCE = """
import VampireHammer
set_option vampire.timeLimit 3
set_option vampire.use_portfolio false
set_option vampire.directProof false
set_option vampire.attributeLemmas false

theorem single (P Q : Prop) (h : P) (f : P → Q) : Q := by
  vampire? only [h, f]
#print axioms single

structure Both (P Q : Prop) : Prop where
  left : P
  right : Q

theorem splitProof (P Q : Prop) (h : P) (g : Q) : Both P Q := by
  vampire? only [h, g] (timeLimit := 2)
#print axioms splitProof

set_option vampire.directProof true in
theorem direct (P : Prop) (h : P) : P := by
  vampire? [h]

theorem partialProof (P Q : Prop) (h : P) (g : Q) : P ∧ Q := by
  vampire? only [h] (leaveGoals := true)
  exact g

theorem pointwise (f g : Nat → Nat) (h : ∀ i, f i = g i) : f = g := by
  vampire? only (directProof := false) [h]

theorem emptyCase (α : Type) (P : Prop) (h : α → P) (hα : Nonempty α) : P := by
  vampire? only [h] (leaveGoals := true)
  exact False.elim (hEmpty hα)
"""


@unittest.skipUnless(PROVER.is_file(), "build Vampire before recording certificates")
class ReplayTests(unittest.TestCase):
    def test_round_trip(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            source = folder / "Probe.lean"
            calls = folder / "calls"
            wrapper = folder / "prover"
            # Force structural decomposition, then use real refutations for both fields.
            wrapper.write_text("""#!/bin/sh
echo run >> "$COUNT"
query=$(cat)
case "$query" in
  *Both*) echo '% SZS status Satisfiable for mock' ;;
  *) printf '%s\\n' "$query" | "$VAMPIRE_BIN" "$@" ;;
esac
""")
            wrapper.chmod(0o755)

            def compile_lean(text):
                source.write_text(text)
                result = subprocess.run(
                    ["lake", "-R", "-KbuildVampire=false", "lean", str(source), "--", "-j1",
                     f"-Dvampire.executable={wrapper}", f"-Dvampire.cacheDir={folder / 'cache'}"],
                    cwd=ROOT, capture_output=True, text=True, timeout=120,
                    env=dict(os.environ, VAMPIRE_BIN=str(PROVER), COUNT=str(calls)),
                )
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                for marker in ("PANIC at ", "sorryAx", "uses 'sorry'"):
                    self.assertNotIn(marker, result.stdout + result.stderr)
                return result.stdout

            log = compile_lean(SOURCE)
            self.assertTrue(calls.read_text())
            suggestions = re.findall(r"\[apply\] (vampire_replay[^\n]*)", re.sub(r"\n    +", " ", log))
            self.assertEqual(len(suggestions), 6, log)
            single, split, direct = suggestions[:3]
            self.assertEqual([x.count(".tstp") for x in suggestions[:3]], [1, 2, 0])
            self.assertTrue(all(".tstp" in x for x in suggestions[3:]))
            self.assertIn("only [h, g] (timeLimit := 2)", split)
            self.assertEqual(direct, "vampire_replay [h]")
            replay = SOURCE
            for suggestion in suggestions:
                replay = re.sub(r"vampire\?.*", lambda _: suggestion, replay, count=1)
            paths = [folder / p for p in re.findall(r'"([^"]+\.tstp)"', replay)]
            self.assertEqual(len(set(paths[:3])), 3)
            for path in paths:
                text = path.read_text()
                self.assertTrue(text.startswith("% VampireHammer query v1 "))
                self.assertIn("SZS output start Proof", text)
                self.assertNotIn("Time elapsed", text)

            calls.write_text("")
            compile_lean(replay)
            self.assertEqual(calls.read_text(), "")
            # Check stale, malformed, missing, and incomplete certificates.
            header, raw = paths[0].read_text().split("\n", 1)
            (folder / "raw.tstp").write_text(raw)
            (folder / "bad.tstp").write_text(header + "\n% SZS status Unsatisfiable\ntff(broken,plain,).\n")
            incomplete = split.replace(f'"{paths[2].relative_to(folder)}"', "")
            compile_lean(replay + f"""
example (P Q : Prop) (h : P) (f : P → Q) : Q := by
  fail_if_success vampire_replay "missing.tstp" only [h, f]
  fail_if_success vampire_replay "bad.tstp" only [h, f]
  fail_if_success {single.replace('[h, f]', '[h]')}
  vampire_replay "raw.tstp" only [h, f]

example (P Q : Prop) (h : P) (g : Q) : Both P Q := by
  fail_if_success {incomplete}
  exact ⟨h, g⟩
""")
            self.assertEqual(calls.read_text(), "")
