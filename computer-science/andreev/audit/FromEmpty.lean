import Lean
import Lean.Replay

/-!
Run through check.py. Imported modules supply data for
reconstruction. The checking environment is created without
imports at trust level zero. Traverse both types and values, including the
constructors of inductives. Never add a user-provided axiom or unsafe code.
-/
open Lean Lean.Elab.Command

abbrev Decls := HashMap Name ConstantInfo

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
def rootName := "Andreev.Paper.endToEnd".toName
def bridgeName := "Andreev.Paper.compile".toName

def message (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def getInfo (source : Environment) (n : Name) : IO ConstantInfo := do
  let some ci := source.find? n | throw (IO.userError s!"Missing {n}")
  return ci

def gather (source : Environment) (roots : Array Name) : IO Decls := do
  let mut keep : Decls := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo[todo.size-1]!
    todo := todo.pop
    if keep.contains n then continue
    let ci ← getInfo source n
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe or partial {n}")
    if let .axiomInfo _ := ci then
      unless allowed.contains n do throw (IO.userError s!"Unexpected axiom {n}")
    keep := keep.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      if !keep.contains dep then todo := todo.push dep
    if let .inductInfo val := ci then
      for dep in val.all do
        if !keep.contains dep then todo := todo.push dep
  return keep

def bootstrap (source : Environment) : IO Environment := do
  let empty ← mkEmptyEnvironment 0
  unless empty.header.trustLevel == 0 && empty.header.moduleNames.isEmpty &&
      empty.constants.size == 0 do throw (IO.userError "Not an empty kernel environment")
  message "Start: 0 constants, 0 modules, trust level 0"
  -- Equality is required by the kernel quotient primitive. Nat and Bool
  -- are the basic types used by the kernel's literal reductions.
  let basic ← gather source #[`Eq, `Nat, `Bool]
  for (_,ci) in basic.toList do
    unless ci.isInductive || ci.isCtor do throw (IO.userError s!"Unexpected bootstrap {ci.name}")
  let core ← Environment.replay basic empty
  let .ok core := core.addDecl .quotDecl | throw (IO.userError "Kernel rejected quotient primitive")
  for n in [`Quot,`Quot.mk,`Quot.ind,`Quot.lift] do
    let some (.quotInfo q) := core.find? n | throw (IO.userError s!"Missing kernel primitive {n}")
    let src ← getInfo source n
    unless q.type == src.type && q.levelParams == src.levelParams do
      throw (IO.userError s!"Quotient type mismatch {n}")
  message s!"Replayed Eq, Nat and Bool, then kernel quotient primitive. {core.constants.size} constants"
  return core

def validate (checked : Environment) (ds : Decls) : IO Unit := do
  for (n, ci) in ds.toList do
    let some c := checked.find? n | throw (IO.userError s!"Absent after replay: {n}")
    unless c.type == ci.type && c.levelParams == ci.levelParams &&
        c.value? == ci.value? && ci.name == n && c.name == n do
      throw (IO.userError s!"Mismatch after replay: {n}")
    if let .thmInfo info := ci then
      let some (.thmInfo actual) := checked.find? n | throw (IO.userError s!"Not a theorem {n}")
      unless info.value == actual.value do throw (IO.userError s!"Proof changed {n}")
    if let .opaqueInfo info := ci then
      let some (.opaqueInfo actual) := checked.find? n | throw (IO.userError s!"Not opaque {n}")
      unless info.value == actual.value do throw (IO.userError s!"Opaque changed {n}")

def addChecked (env : Environment) (t : TheoremVal) : IO Environment := do
  match env.addDecl (.thmDecl t) with
  | .error _ => throw (IO.userError s!"Kernel rejected {t.name}")
  | .ok next => return next

def finalStep (env source : Environment) : IO Environment := do
  let some (.thmInfo root) := source.find? rootName | throw (IO.userError "Missing conclusion")
  let some (.thmInfo bridge) := source.find? bridgeName | throw (IO.userError "Missing bridge")
  if env.contains rootName || env.contains bridgeName then throw (IO.userError "Already present")
  unless (root.value.getUsedConstantsAsSet.contains bridgeName) &&
      !(root.type.getUsedConstantsAsSet.contains bridgeName) do
    throw (IO.userError "Expected the bridge in the proof and outside its statement")
  match env.addDecl (.thmDecl root) with
  | .ok _ => throw (IO.userError "Accepted with absent bridge")
  | .error (.unknownConstant _ n) =>
    unless n == bridgeName do throw (IO.userError s!"Unexpected missing name {n}")
    message s!"Kernel rejected unchanged {rootName} with missing proof {n}"
  | .error _ => throw (IO.userError "Failed for a different reason")
  let env ← addChecked env bridge
  let env ← addChecked env root
  message s!"Kernel accepted {bridgeName} and then the identical {rootName} proof"
  return env

/-- Import the reference from the compiler distribution before giving
Lean access to any project or package directory. The kernel itself supplies
the four Quot constants. The bootstrap inductives also come from Init. -/
def inputs (libs : List String) : IO (Environment × Environment) := do
  let builtin ← getBuiltinSearchPath (← getBuildDir)
  searchPathRef.set builtin
  let reference ← importModules #[{module := `Init}] {}
  searchPathRef.set (builtin ++ libs.map System.FilePath.mk)
  let source ← importModules #[{module := "EntryPoints".toName}] {}
  return (reference, source)

/-- The Python driver compares these exact types and proof references with
the manuscript inventory. Read them back from the target environment. -/
def report (checked : Environment) (n : Name) (m : Name) : IO Unit := do
  let some (.thmInfo info) := checked.find? n | throw (IO.userError s!"Not a theorem {n}")
  let refs := info.value.getUsedConstantsAsSet.toList.map Name.toString
  let shape := (reprStr info.type).replace "\n" " "
  IO.println ("Result\t" ++ n.toString ++ "\t" ++ m.toString ++ "\t" ++
    String.intercalate " " refs ++ "\t" ++ shape)

def main (args : List String) : IO Unit := do
  let modules :: index :: libs := args | throw (IO.userError "Run python3 check.py")
  let (reference,source) ← inputs libs
  let mut project : NameSet := {}
  let mut roots : Array Name := #[]
  for s in (← IO.FS.readFile modules).splitOn "\n" do
    if !s.isEmpty then project := project.insert s.toName
  unless project.toList.length == 2198 do throw (IO.userError "Project module list")
  for s in (← IO.FS.readFile index).splitOn "\n" do
    if s.startsWith "#" || s.isEmpty then continue
    let [_,name,mod,_,_] := s.splitOn "\t" | throw (IO.userError "Malformed type row")
    let n := name.toName
    let some (.thmInfo _) := source.find? n | throw (IO.userError s!"Missing theorem {n}")
    let some idx := source.getModuleIdxFor? n | throw (IO.userError s!"No module for {n}")
    unless source.header.moduleNames[idx.toNat]! == mod.toName && project.contains mod.toName &&
        !roots.contains n do throw (IO.userError s!"Unexpected source {n}")
    roots := roots.push n
  unless roots.size == 38 && roots[35]! == rootName && roots[36]! == bridgeName do
    throw (IO.userError "Invalid roots")
  let boot ← bootstrap reference
  for m in project do
    unless source.header.moduleNames.contains m do throw (IO.userError s!"Missing input module {m}")
  let all ← gather source roots
  let mut externalDs : Decls := {}
  let mut localDs : Decls := {}
  let mut lt := 0
  let mut et := 0
  let mut mods : NameSet := {}
  for (n,ci) in all.toList do
    let some idx := source.getModuleIdxFor? n | throw (IO.userError s!"No source for {n}")
    let m := source.header.moduleNames[idx.toNat]!
    if let .axiomInfo a := ci then
      let some (.axiomInfo r) := reference.find? n | throw (IO.userError s!"Not a standard axiom {n}")
      unless allowed.contains n && a.type == r.type && a.levelParams == r.levelParams do
        throw (IO.userError s!"Axiom type mismatch {n}")
      message s!"Axiom {n} matches Init, from {m}"
    if boot.contains n then continue
    if project.contains m then
      if let .thmInfo _ := ci then lt := lt+1
      localDs := localDs.insert n ci
      mods := mods.insert m
    else
      if let .thmInfo _ := ci then et := et+1
      externalDs := externalDs.insert n ci
  unless allowed.all (fun n => externalDs.contains n) do throw (IO.userError "Unexpected axiom list")
  message (s!"Closure of {roots.size} results: {all.size} names. " ++
    s!"{localDs.size} project names ({lt} theorems, {mods.toList.length} modules), " ++
    s!"{externalDs.size} external names to replay ({et} theorems)")
  let one ← gather source #[rootName]
  let mut total := 0
  let mut th := 0
  for (n,ci) in one.toList do
    unless all.contains n do throw (IO.userError s!"Closure not included: {n}")
    if localDs.contains n then
      total := total+1
      if let .thmInfo _ := ci then th := th+1
  message s!"Closure of endToEnd alone: {one.size} names, {total} in the project ({th} theorems)"
  for n in roots do
    if n != rootName && one.contains n then message s!"Also reached from endToEnd: {n}"
  let env ← Environment.replay externalDs boot
  validate env externalDs
  message s!"Kernel replay of external dependencies complete. {env.constants.size} constants"
  let env ← Environment.replay ((localDs.erase rootName).erase bridgeName) env
  let env ← finalStep env source
  validate env all
  unless env.header.trustLevel == 0 && env.header.moduleNames.isEmpty do
    throw (IO.userError "Unexpected import or trust level")
  let mut ax : NameSet := {}
  for (n,c) in env.constants.toList do
    if let .axiomInfo _ := c then ax := ax.insert n
    if c.isUnsafe || c.isPartial then throw (IO.userError s!"Disallowed {n}")
  unless ax.toList.length == 3 && allowed.all (fun n => ax.contains n) do
    throw (IO.userError "Unexpected axioms in final environment")
  for n in roots do
    let state := (((CollectAxioms.collect n).run env).run {}).2
    for a in state.axioms do
      unless allowed.contains a do throw (IO.userError s!"Unexpected dependency of {n}: {a}")
    let some idx := source.getModuleIdxFor? n | throw (IO.userError s!"Missing module {n}")
    report env n source.header.moduleNames[idx.toNat]!
    message s!"Replayed {n}, axioms {state.axioms.toList}"
  message (s!"Kernel replayed {roots.size} results. Target environment has {env.constants.size} " ++
    s!"constants, 0 imports, trust level 0, precisely {ax.toList}.")
