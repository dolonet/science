import Grid
import Lean
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let src ← getEnv
  let mut seen : HashMap Name (Name × ConstantInfo) := {}
  let mut skips := 0
  let mut main := 0
  let mut distinct := 0
  let mut thms : NameSet := {}
  for mod in src.header.moduleNames, data in src.header.moduleData do
    if mod == `Grid || (`Grid).isPrefixOf mod then
      for ci in data.constants do
        if let .thmInfo _ := ci then
          thms := thms.insert ci.name
          main := main + 1
        if ci.isUnsafe || ci.isPartial then
          skips := skips + 1
        else
          if let some prev := seen.find? ci.name then
            if (prev.2.type != ci.type) then throwError "Mismatched types {ci.name}"
            if let .thmInfo _ := ci then logInfo m!"Same theorem name and type {ci.name} in {prev.1} and {mod}"
          else distinct := distinct + 1
          seen := seen.insert ci.name (mod,ci)
  logInfo m!"Theorem entries {main}, distinct theorem names {thms.toList.length}"
  logInfo m!"Distinct safe declarations {distinct}, omitted compiler support entries {skips}"
