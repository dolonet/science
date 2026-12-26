import Grid.LiveSpace

/-! Simultaneous accounting of the outer controller, physical directory
and witness heads, and padded nested queries. The outer counters come
from the same traversal that computes the answer. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn BudgetRun
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

def charge (P : Port F) (b : Engine) (p : Program) (s : List Bool) :=
  let M := P.bits.length
  let g := rank p
  let a := traceAt P b p s (steps M g)
  steps M g + (a.fields*(2*M)+a.queries) + a.witness +
    a.jobs*(steps M 38 + movement M 38 (g+38))

def work (M g : ℕ) := Fetch.work M g + steps M g*witnessCap M

theorem charge_le (P : Port F) (b : Engine) (p : Program) (s : List Bool) :
    charge P b p s ≤ work P.bits.length (rank p) := by
  let M := P.bits.length
  let g := rank p
  let t := steps M g
  let a := traceAt P b p s t
  obtain ⟨hf,hw,hq,hj⟩ := traceAt_values P b p s t
  have hh : (code P (root D b p)).height ≤ g := by
    rw [root,gen_code]
    exact compile_height _ _ _ _
  have hf' : a.fields ≤ reloadCap M g := hf.trans_le (reads_at P _ _ s g t hh le_rfl)
  have hm : a.fields*(2*M)+a.queries ≤ movement M g (g+38) :=
    Nat.add_le_add (Nat.mul_le_mul_right _ hf') hq
  unfold charge work
  change t + (a.fields*(2*M)+a.queries) + a.witness +
    a.jobs*(steps M 38 + movement M 38 (g+38)) ≤ Fetch.work M g + t*witnessCap M
  calc
    _ ≤ t + movement M g (g+38) + t*witnessCap M +
        (t*jobCap M)*(steps M 38 + movement M 38 (g+38)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hm t) hw)
        (Nat.mul_le_mul_right _ hj)
    _ = _ := by unfold Fetch.work ticks; dsimp only [t]; ring

theorem witness_polynomial : HasBound (fun M _ => witnessCap M) :=
  bound_mul (bound_add (bound_mul (bound_const 2) bound_first) (bound_const 4))
    (bound_add (bound_mul (bound_const 4) bound_first) (bound_const 3))

theorem polynomial (g : ℕ) :
    ∃ C e : ℕ, ∀ M, work M g + certificateLimit M g ≤ C*(M+1)^e := by
  obtain ⟨C,e,h⟩ := Fetch.polynomial g
  have hb : HasBound (fun M _ => Fetch.work M g + certificateLimit M g) :=
    ⟨C,e,fun a b => (h a).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) _))⟩
  obtain ⟨C',e',h'⟩ := bound_add hb (bound_mul (polyStep g) witness_polynomial)
  refine ⟨C',e',fun M => ?_⟩
  have H := h' M 0
  simp only [Nat.add_zero] at H
  simpa only [work,Nat.add_right_comm] using H

end Grid.Physical.Live
