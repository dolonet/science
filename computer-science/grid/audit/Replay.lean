import Grid
import Lean
import Lean.Replay

/-! Replay the Grid declarations into an environment containing the
external imports alone. The target environment starts at trust level 0. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let src ← getEnv
  let isGrid := fun (m : Name) => m == `Grid || (`Grid).isPrefixOf m
  let mut ext : Array Import := #[]
  let mut mods := 0
  let mut all : HashMap Name ConstantInfo := {}
  let mut thms : NameSet := {}
  let mut generated := 0
  for mod in src.header.moduleNames, data in src.header.moduleData do
    if isGrid mod then
      mods := mods + 1
      for i in data.imports do
        if !isGrid i.module then ext := ext.push i
      for ci in data.constants do
        if let .thmInfo _ := ci then thms := thms.insert ci.name
        if ci.isUnsafe || ci.isPartial then
          generated := generated + 1
        else
          if let .axiomInfo _ := ci then throwError "Unexpected safe project axiom {ci.name}"
          all := all.insert ci.name ci
  let base ← importModules ext {} 0
  if base.header.trustLevel != 0 then throwError "Nonzero target trust level"
  for m in base.header.moduleNames do
    if isGrid m then throwError "Unclean base {m}"
  for (n, _) in all.toList do
    if base.contains n then throwError "Already present in base {n}"
  logInfo m!"Grid modules {mods}, distinct theorems {thms.toList.length}, constants for replay {all.size}"
  logInfo m!"Generated partial or unsafe support constants omitted by replay {generated}"
  let target ← base.replay all
  for n in thms do
    if !target.contains n then throwError "Missing theorem {n}"
  if thms.isEmpty then throwError "No theorems found"
  logInfo m!"Replay passed at trust level {target.header.trustLevel}"
