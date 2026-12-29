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
then compares staging, proof-selector projection and saturation refinement
individually, keeping focused search enabled for each comparison. Use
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

## Polymorphic export

The [five declarations](polymorphic-declarations.json) exercise the
focused TH1 retry, native search and mixed-universe replay. Compare the
two configurations with the same search budget and premise lists.

```sh
python3 Tests/evaluate-premises.py --mathlib --focused-search --mode worklist \
  --declarations Tests/testdata/fixed-premises/polymorphic-declarations.json \
  --search-seconds 2 --deadline 25 --no-ablations
python3 Tests/evaluate-premises.py --mathlib --focused-search --mode worklist \
  --declarations Tests/testdata/fixed-premises/polymorphic-declarations.json \
  --search-seconds 2 --deadline 25 --no-ablations --disable irFocusedSpecialization
```

Check `kernel_success` and the search routes in `phases`. A successful
TF1 refutation can still need a separate TF0 proof. These are development
examples selected for coverage. Timing and the winning route can vary.

### How the retry was selected

In a historical panel of 1,737 fixed-premise declarations, 425 of 499
search-only misses began with a TH1 timeout. Of 882 proof timeouts,
605 had a Vampire process open at the deadline. The panel was selected
from earlier regressions and includes successful controls.

A separate rendering experiment sampled 400 distinct modules from
that panel, split equally into development and comparison sets. Each
half targeted 154 historical TH1 and 46 TF1 inputs, including 68 previous
successes. It used the theorem type, local hypotheses and at most ten
named premises. All three primary exports were available on 197 and 195
goals respectively. The table counts standalone Vampire refutations on
the subset where native focused TH1 timed out, using one 100 ms strategy
per input. Each alternative used its first-order encoding when available
and its native rendering otherwise.

| Export before fixing lambda lifting | Development (122 timeouts) | Separate modules (137 timeouts) |
| --- | ---: | ---: |
| Original premises in first-order form | 12 | 12 |
| Plan-based unfolding | 15 | 14 |
| Instance specialization | 33 | 24 |

Fixing lambda lifting made first-order export available on 30 of 30
previously unencodable specialized problems in development and 28 of 32
in the separate modules. Counting **only** specialized first-order
refutations after the fixes gives 37 of 122 and 31 of 137, across 13
and 12 top-level Mathlib areas respectively. Some uses of `Prop` as a
type argument still prevent TF1 encoding. These short solver probes
measure representation coverage. Only the source replay and fixed-premise
tests check proofs in Lean.

## Unfolding after a timeout

The [plan examples](plan-declarations.json) use list operations, ordinals,
multisets and geometry. Inspect `phases` for `unfolding plan route` as
well as `kernel_success`. These cases were selected for diagnosis from
the comparison panel. Other routes may also solve them.

```sh
python3 Tests/evaluate-premises.py --mathlib --focused-search --mode worklist \
  --declarations Tests/testdata/fixed-premises/plan-declarations.json \
  --search-seconds 5 --deadline 35 --no-ablations
python3 Tests/evaluate-premises.py --mathlib --focused-search --mode worklist \
  --declarations Tests/testdata/fixed-premises/plan-declarations.json \
  --search-seconds 5 --deadline 35 --no-ablations --disable irPlanRetry
```

## Saturation refinement

The two development regressions in `saturation-declarations.json` cover
a folded existential in measure theory and a guard in graph theory.
Compare with the same premises and focused search enabled in both runs.

```sh
python3 Tests/evaluate-premises.py --mathlib --focused-search --mode worklist \
  --declarations Tests/testdata/fixed-premises/saturation-declarations.json \
  --search-seconds 2 --deadline 30 --no-ablations
python3 Tests/evaluate-premises.py --mathlib --focused-search --mode worklist \
  --declarations Tests/testdata/fixed-premises/saturation-declarations.json \
  --search-seconds 2 --deadline 30 --no-ablations --disable irSaturationRefinement
```

To measure how often the structural clue occurs in prior runs, pass one
or more archived solver logs in a consistent order. Omit `--comparison`
to run without outcome labels.

```sh
python3 Tests/analyze-saturations.py path/to/*solver-stdout.tgz \
  --comparison path/to/comparison-search10.tsv
```

The analyzer counts each theorem once. `short_clause` means that at least
one complete saturation block has a short goal clause containing a
symbol of the form `c23_name`. `first_short_clause` checks only the first
complete block seen per theorem, so repeated queries cannot increase
that count. `alias_new_token` counts theorems where a short goal clause
reaches additional symbols through ground naming axioms in the same block.
`short_with_aliases` is combined coverage and `alias_only` counts theorems
with no direct short-clause tokens across the saved runs.
The comparison labels are joined after extracting the features. The
leave-one-domain-out range recomputes coverage with each top-level Mathlib
area omitted in turn.

Across eight archived sequential and CNF/Skolem runs, 60,121 complete
blocks covered 2,558 theorems from 1,531 modules. The first complete block
had this clue for 1,549 theorems (60.6%). Considering any complete block
gave 2,037 (79.6%), with 79.0–80.2% coverage when omitting one area at a
time. These are upper bounds on available hints in the saved output.
A usable equation also needs a match in the current rendering, a suitable
Lean reduction and a checked proof. Solve rates require separate replays.

In a local replay with a ten-second limit and fixed premises, checked
proofs rose from 9 to 11 across 18 goals in 15 modules. Both new proofs
cited a generated equivalence. Disabling only `irSaturationRefinement`
reproduced both failures. These examples
informed the design. In a separate sample of 37 modules chosen for a
short negative goal clause, four outcomes changed on the first pass.
On paired repeats, both builds solved three of those goals. Only the
revised build consistently proved the fourth, `isAlgebraic_zero`, by
leaving time for ground replay of an existing refinement. No new
equation was involved in that proof.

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

The current pass prioritizes compositions `g (f x)` already present in
the facts. It shares a single budget across discovery, observed pairs,
projection checks and the remaining pairs of up to 32 unary functions.
[Regression tests](../../IR/DefinitionalInverseTests.lean) exercise a
composition after 32 unrelated functions, separate applications, polymorphic
functions and a composition that fails the cancellation check.

In a new comparison on 176 declarations across nine modules, the revised
exporter and `02b98f9` proved the same 84 goals.
The two-second searches had focused search disabled. Neither build hit
the 24-second wall deadline. In 164 cases all attempted prover inputs
were byte-identical. With varying concurrent load the median paired ratio
of total export times was 1.36. A separate check timed both inverse passes
in alternating order on the same 65 inputs from 18 declarations. The
revised pass took 15% longer at the median in that interpreted Lean run.
In a stress case with 38 unrelated unary functions before a cancellation,
only the revised pass supplied the needed inverse and replayed the proof.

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
