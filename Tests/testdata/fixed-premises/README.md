# Fixed-premise evaluation

Build VampireHammer and run the four bundled cases with the default grounding modes and feature ablations.

```sh
python3 Tests/evaluate-premises.py --deadline 10
```

With a built Mathlib checkout in `.lake/packages/mathlib`, run the tracked held-out declarations.

```sh
python3 Tests/evaluate-premises.py --mathlib \
  --declarations Tests/testdata/fixed-premises/mathlib-declarations.json \
  --deadline 24 --search-seconds 2 --no-ablations
```

The manifest lists the import module, target declaration, earlier premise
names, and any target hypothesis names. Each declaration and configuration
gets its own Lean process and wall deadline. The JSONL report includes
kernel success, Vampire's SZS status, assertion and initial-clause counts
where available, and stage timings. Translation records include the supplied
source count, translated fact count, and rejected source names and reasons.
Source names can refer to specialized instances. Logs and prover inputs
are saved with the report. Use `--core-build` with a frozen Lean build
directory to hold the exporter fixed across a run.
Older builds without the grounding-mode option run as `current`.
Unavailable feature switches are reported as `null`.

`--search-seconds` sets Vampire's search budget independently of the
outer `--deadline`. By default the runner uses 75% of the wall deadline,
rounded down to at least one second.

Use `--focused-search` to include the normal focused route. The runner
then compares staging and proof-selector projection individually, keeping
focused search enabled for both comparisons. Use
`--disable irConstructorWitness` to test the effect of rewriting the goal
with a selected constructor witness. Give the search more than one
second so the tactic can enter the focused route. For example, the following
command compares routes on the bundled Mathlib declarations.

```sh
python3 Tests/evaluate-premises.py --mathlib --focused-search --mode worklist \
  --declarations Tests/testdata/fixed-premises/mathlib-declarations.json \
  --deadline 24 --search-seconds 10
```

When the evaluator kills Lean at the wall deadline, Lean has no opportunity
to report a tactic error. The JSONL field `active_stages_at_timeout` lists
stages and routes whose start markers had no corresponding end marker in
`timing.log`. An empty list means no open marker was recorded, as can happen
during imports or with older builds.

To add a case directly, write a Lean file importing `FixedPremiseEval`
and use `fixed_premises [lemma, h] using referenceProof` in a theorem proof.
For an existing theorem, use
`fixed_premise_declaration Example.target [Example.lemma, h]`. Pass the
Lean file as a positional argument to the runner.

`--reference` adds a diagnostic rerun for each selected grounding mode.
It feeds checked instances of selected premises extracted from the
reference proof into a fresh run. To compare the missed-instance fixture
with both grounding modes under the same settings, run the following.

```sh
python3 Tests/evaluate-premises.py Tests/testdata/fixed-premises/Worklist.lean \
  --mode current --mode worklist --disable irGuardedCarriers \
  --no-ablations --reference --deadline 5
```

## Definitional inverse follow-up

The archived Mathlib comparison checked 49 of 176 goals on the original
build and 75 on the updated build. A follow-up on the updated build changed
only `vampire.definitionalInverses` to `false`. It retained all 75 checked
proofs and checked 79 goals. All 176 reached Vampire and none hit the outer
deadline, compared with six deadline hits in the archived default run.
The two updated-build runs used Lean 4.35.0, Vampire revision
`487a35e295a2965e1b579260686b56f344deae24`, worklist grounding, two seconds
of Vampire search, a 24-second wall deadline, and `maxHeartbeats 600000`.
The harness used up to four concurrent processes with caching, direct proof,
focused search, parallel routes, portfolio, goal decomposition, and reference
instances disabled. A checked result required a Vampire invocation, Lean
replay, and the held-out dependency audit.

Fresh default runs reproduced the pre-solver deadline for
`Fin.consCases_cons`, `Fin.cons_inj`, and `Fin.ne_zero_of_lt`.
`Fin.natCast_mono`, the fourth improvement against the archive, also passed
with inverses enabled on confirmation. For `Fin.ne_zero_of_lt`, disabling
inverses alone gave a checked TF1 proof in 4.32 seconds end to end. Turning
off only equation closure, instantiated-definition alignment, or coercion
normalization still hit the deadline after the initial translation of 40
facts. Turning off all post-grounding alignment with
`vampire.irAlignDefinitions false` also solved this Fin case, but is a broader
ablation. Under that broader switch, `List.Vector.tail_ofFn`,
`List.Vector.head_ofFn`, `List.Vector.get_cons_succ`, and
`Finset.Nonempty.piFinset_const` still replayed, while
`DFinsupp.comapDomain_zero` and `DFinsupp.erase_same` did not. Both DFinsupp
proofs replayed with only inverses disabled.

The current pass tests ordered pairs of up to 32 observed unary functions.
A proposed first pass would prioritize compositions `g (f x)` already
present in the facts. The broader fallback would share one heartbeat budget
across the remaining pairs.

The following fixture exercises a checked inverse fact. Save it as
`InverseProbe.lean` and run both commands from a built checkout.

```lean
import VampireHammer

set_option vampire.directProof false
set_option vampire.focusedSearch false
set_option vampire.decomposeGoals false
set_option vampire.parallel false
set_option vampire.use_portfolio false
set_option vampire.rewriteIndexLemmas false
set_option vampire.irAlignDefinitions true
set_option vampire.timeLimit 2
set_option trace.vampire.unfold true
set_option trace.vampire.routes true

structure Wrap where
  value : Nat

def peel (x : Wrap) : Nat := x.value
def put (x : Nat) : Wrap := ⟨x⟩

example (P : Nat → Prop) (x : Nat) (hx : P (peel (put x))) : P x := by
  vampire only [hx]
```

```sh
lake env lean -Dvampire.definitionalInverses=true InverseProbe.lean
lake env lean -Dvampire.definitionalInverses=false InverseProbe.lean
```

With inverses enabled, Vampire's TF0 refutation cited the generated
`∀ x : Nat, peel (put x) = x` and replayed. With inverses disabled, the
two-second search timed out. Two controls replayed in both settings:
`peel x = peel y` and `P x` imply `P y`, and `P (put (peel x))` implies
`P x`, with `P : Wrap → Prop` in both controls.

The complete historical 176-goal manifest is not bundled. The tracked
manifest runs the smaller set of examples described above. To rerun the selected
Fin case with a built Mathlib checkout, save the following as
`FinInverseCase.lean`. Run the command, change the inverse option to
`true`, and repeat. Keep the alignment switch enabled for the
inverse-only comparison.

```lean
import Mathlib.Data.Fin.Basic
import FixedPremiseEval

set_option maxHeartbeats 600000
set_option vampire.cache false
set_option vampire.irAlignDefinitions true
set_option vampire.definitionalInverses false

fixed_premise_declaration Fin.ne_zero_of_lt
  [Fin.ne_of_gt, instNeZeroNatHAdd_1, Nat.instNeZeroSucc,
   Fin.lt_of_le_of_lt, Fin.zero_le, hab]
```

```sh
python3 Tests/evaluate-premises.py FinInverseCase.lean --mathlib \
  --mode worklist --no-ablations --deadline 24 --search-seconds 2
```
