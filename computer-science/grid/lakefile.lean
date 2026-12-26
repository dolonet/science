import Lake
open Lake DSL

package grid

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "b5eba595428809e96f3ed113bc7ba776c5f801ac"

lean_lib Grid where
  srcDir := "Proofs"

@[default_target]
lean_lib MainTheorems where
  srcDir := "Statements"
