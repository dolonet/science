import Lean
import Lean.Replay

/-! Reload project declarations, check them again in an environment containing
only the imported library dependencies, and inspect the resulting dependencies
of every local theorem with Lean's own axiom collector. -/
open Lean Lean.Elab.Command

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root : Import := {module := "EntryPoints".toName}
  let source ← importModules #[root] {}
  let mut base : Array Import := #[]
  let mut modules := 0
  let mut constants : HashMap Name ConstantInfo := {}
  let mut theoremNames : Array Name := #[]
  let mut skipped := 0
  for i in [:source.header.moduleNames.size] do
    let m := source.header.moduleNames[i]!
    if args.contains m.toString then
      modules := modules + 1
      for ci in source.header.moduleData[i]!.constants do
        if let .axiomInfo a := ci then
          unless a.isUnsafe do throw (IO.userError s!"Local postulate {ci.name}")
        if let .thmInfo _ := ci then
          theoremNames := theoremNames.push ci.name
        if ci.isUnsafe || ci.isPartial then
          skipped := skipped+1
        constants := constants.insert ci.name ci
    else
      base := base.push {module := m}
  unless modules == args.length && modules > 0 && theoremNames.size > 0 do
    throw (IO.userError s!"Reachability failure {modules}/{args.length}")
  let lib ← importModules base {}
  for (n,_) in constants.toList do
    if lib.contains n then
      throw (IO.userError s!"Local declaration already in base {n}")
  let checked ← Environment.replay constants lib
  let mut state : CollectAxioms.State := {}
  for n in theoremNames do
    unless checked.contains n do
      throw (IO.userError s!"Missing theorem {n}")
    state := (((CollectAxioms.collect n).run checked).run state).2
  for a in state.axioms do
    unless ["propext","Classical.choice","Quot.sound"].contains a.toString do
      throw (IO.userError s!"Unexpected dependency {a}")
  IO.println s!"Kernel replay: {modules} modules; {theoremNames.size} theorem declarations including compiler-generated lemmas; {skipped} partial or unsafe support declarations excluded."
  IO.println s!"Theorem dependencies: {state.axioms.toList}"
