import Grid
import Lean

/-! Traverse all theorem declarations from every Grid module, including private declarations,
using the implementation of Lean 4.8's #print axioms. The allow-list is closed. -/
open Lean Lean.Elab.Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut thms := 0
  let mut st : CollectAxioms.State := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Grid || (`Grid).isPrefixOf mod then
      modules := modules + 1
      for ci in data.constants do
        if let .thmInfo _ := ci then
          thms := thms + 1
        else continue
        let (_, updated) := ((CollectAxioms.collect ci.name).run env).run st
        st := updated
  if thms == 0 then throwError "empty audit"
  for ax in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  logInfo m!"Grid modules {modules}, theorem declarations including auxiliary lemmas {thms}"
  logInfo m!"Transitive axiom dependencies {st.axioms.toList}"
