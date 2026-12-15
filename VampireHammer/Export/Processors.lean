import VampireHammer.Options

namespace VampireHammer.Export.Internal.Processors

open Lean

/-- Linux reports the allowed logical CPUs as a sorted list of disjoint
singletons and inclusive ranges. Ignore the whole field on a parse error. -/
def affinityCount? (status : String) : Option Nat := do
  let key := "Cpus_allowed_list:"
  let some line := (status.splitOn "\n").find? (·.startsWith key) | none
  let mut count := 0
  let mut next := 0
  for item in (line.drop key.length).trimAscii.toString.splitOn "," do
    let (lo, hi) ← match item.splitOn "-" with
      | [id] => do
        let n ← id.toNat?
        pure (n, n)
      | [lo, hi] => do pure (← lo.toNat?, ← hi.toNat?)
      | _ => none
    guard (next ≤ lo && lo ≤ hi)
    count := count + (hi - lo + 1)
    next := hi + 1
  return count

/-- `getHardwareConcurrency` can count the entire host even inside a
single-CPU job. Read the process mask once, when Lean loads the Hammer. -/
private initialize availableProcessors : Nat ← do
  let hardware := max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat
  if System.Platform.isLinux then
    try
      if let some allowed := affinityCount? (← IO.FS.readFile "/proc/self/status") then
        return min hardware allowed
    catch _ => pure ()
  return hardware

/-- A query inherits its enclosing search's allocation. Otherwise use the
process allocation. The internal override also permits deterministic tests. -/
def budget (options : Options) : Nat :=
  max 1 (options.get `vampire.internal.processorBudget availableProcessors)

def withBudget (options : Options) (processors : Nat) : Options :=
  options.set `vampire.internal.processorBudget (max 1 processors)

/-- Positive user settings cap the portfolio; zero fills its allocation. -/
def portfolioWorkers (options : Options) : Nat :=
  let available := budget options
  let requested := vampire.portfolioCores.get options
  if requested == 0 then available else min requested available

/-- Direct search gets the extra processor when the budget is odd. -/
def split (processors : Nat) : Nat × Nat :=
  ((processors + 1) / 2, processors / 2)

end VampireHammer.Export.Internal.Processors
