import Lake
open Lake DSL

package andreev

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "b5eba595428809e96f3ed113bc7ba776c5f801ac"

-- Keep import names stable across source directories.
private def modulesIn (dir : String) : Array Lean.Name :=
  let lines := (include_str "audit/sources.sha256").splitOn "\n"
  let folder := dir ++ "/"
  (lines.filterMap fun line => do
    let [_, file] := line.splitOn "  " | none
    guard (file.startsWith folder)
    let name := (file.drop folder.length).dropRight ".lean".length
    return (name.replace "/" ".").toName).toArray

lean_lib AndreevFieldTests where
  srcDir := "Proofs/FieldTests"
  roots := modulesIn "Proofs/FieldTests"

lean_lib AndreevRepresentation where
  srcDir := "Proofs/Representation"
  roots := modulesIn "Proofs/Representation"

lean_lib AndreevReduction where
  srcDir := "Proofs/Reduction"
  roots := modulesIn "Proofs/Reduction"

lean_lib AndreevInterpolation where
  srcDir := "Proofs/Interpolation"
  roots := modulesIn "Proofs/Interpolation"

lean_lib AndreevProjections where
  srcDir := "Proofs/Projections"
  roots := modulesIn "Proofs/Projections"

lean_lib AndreevUniversal where
  srcDir := "Proofs/Universal"
  roots := modulesIn "Proofs/Universal"

lean_lib AndreevExtensions where
  srcDir := "Proofs/Extensions"
  roots := modulesIn "Proofs/Extensions"

lean_lib AndreevSupplement where
  srcDir := "Proofs/Supplement"
  roots := modulesIn "Proofs/Supplement"

@[default_target]
lean_lib AndreevStatements where
  srcDir := "Statements"
  roots := modulesIn "Statements"

lean_lib AndreevChecks where
  srcDir := "audit"
  roots := #[`EntryPoints]
