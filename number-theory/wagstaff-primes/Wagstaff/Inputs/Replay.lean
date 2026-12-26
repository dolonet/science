module

public import Wagstaff.Step
public import HexECPP.Import
public meta import HexECPP.Import
public import HexPrimalityTheory.Prime
public import Lean.Elab.Term

/-!
The largest auxiliary prime has 1231 bits. Hex's standard `ecpp` tactic
accepts subjects through 512 bits and certificates with at most 20 curve
rows. Here each declaration checks just one row against an independently
established child prime. We use the Hex checker with the additional size
bound required by `Wagstaff.primeStep`.
-/

@[expose] public section

namespace Wagstaff

open Lean Elab Term Meta Hex.ECPP

private meta def rowBudget : ImportBudget :=
  { defaultImportBudget with
    maxDigits := 400
    maxRows := 1
    maxIntegerBits := 1280
    maxScalarBits := 1280
    maxInverseOps := 2560 }

/-- Elaborate a saved PARI row as an application of `Wagstaff.primeStep`.
Conversion proposes modular inverses. The kernel checks the row arithmetic
and size inequality by reduction, and the child at its actual subject. -/
elab "wagstaff_step% " src:str child:ident : term => do
  let input ← match parsePari rowBudget src.getString with
    | .ok input => pure input
    | .error e => throwError "bad ECPP row ({repr e})"
  let [row] := input.rows | throwError "expected one ECPP row"
  let q := input.endpoint
  let hq ← elabTermEnsuringType child (mkApp (mkConst ``Nat.Prime) (mkRawNatLit q))
  -- convertRow uses the child's subject only. Its dummy leaf is discarded.
  let .ok (.step n a b x y d ws _) := convertRow rowBudget row (.base (.small q))
    | throwError "ECPP row failed arithmetic verification"
  let inv ← mkListLit (mkConst ``Nat) (ws.map mkRawNatLit)
  let eq ← mkEqRefl (mkConst ``Bool.true)
  let args := #[n, a, b, x, y, d, q].map mkRawNatLit
  return mkAppN (mkConst ``Wagstaff.primeStep) (args ++ #[inv, hq, eq, eq])

end Wagstaff
