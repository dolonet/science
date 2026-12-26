import Grid.StaticChargeMain

/-! Movement and loop counts, with coefficients fixed by the file alone. -/
namespace Grid.Physical.Static.Charge
open Scan Direct Run
open Dispatch (Mark Stack Meter Machine)
variable {a b c e g h m t B d : ℕ}
variable (A : Input B d m t)

open BudgetRun

theorem polyQuery : HasBound (fun M _ => queryCap M M) := by
  have twoM := bound_mul (bound_const 2) bound_first
  exact bound_mul (bound_add (bound_const 2)
    (bound_mul twoM (bound_add bound_first (bound_const 1)))) twoM

theorem polyLimit (k : ℕ) {f : ℕ → ℕ} (h : HasBound (fun M _ => f M)) :
    HasBound (fun M _ => stepLimit M k (f M)) := by
  have twoM := bound_mul (bound_const 2) bound_first
  have move : HasBound (fun M _ => Fetch.queryMoves M k) :=
    bound_add twoM (bound_mul (bound_mul twoM (bound_const k)) bound_first)
  exact bound_add (bound_add (bound_const 1) (bound_mul (bound_const k) polyQuery))
    (bound_add (bound_add (bound_add polyQuery move) twoM) h)

theorem polyInner (k : ℕ) : HasBound (fun M _ => inner M k) :=
  bound_mul (Fetch.polyStep 38) (polyLimit k (f:=fun _ => 0) (bound_const 0))

theorem polyTariff (k : ℕ) : HasBound (fun M _ => tariff M k) := by
  have h : HasBound (fun M _ => overhead M) :=
    bound_add (bound_add (bound_mul (bound_const 2) Live.witness_polynomial)
      (bound_mul (bound_const 3) bound_first)) (bound_const 4)
  exact bound_add h (bound_mul Fetch.polyCap
    (bound_add (bound_add (polyInner k) (bound_mul (bound_const 4) bound_first)) (bound_const 5)))

theorem polyCompute (P : File) : HasBound (fun M _ => computeBound M P) :=
  bound_mul (Fetch.polyStep P.grade)
    (polyLimit (sizeCode P.root) (f:=fun M => tariff M _) (polyTariff _))

def reserve (M : ℕ) (P : File) :=
  computeBound M P + inner M (sizeCode P.root) + Dispatch.steps M P.grade +
    Dispatch.steps M 38 + Wire.certificateLimit M P.grade

theorem polynomial (P : File) : ∃ K e : ℕ, ∀ M, reserve M P ≤ K*(M+1)^e := by
  have hc : HasBound (fun M _ => Wire.certificateLimit M P.grade) :=
    bound_mul Live.witness_polynomial
      (bound_pow P.grade (bound_add bound_first (bound_const 4)))
  obtain ⟨K,e,h⟩ := bound_add (bound_add (bound_add
    (bound_add (polyCompute P) (polyInner (sizeCode P.root))) (Fetch.polyStep P.grade))
    (Fetch.polyStep 38)) hc
  exact ⟨K,e,fun M => h M 0⟩

end Grid.Physical.Static.Charge
