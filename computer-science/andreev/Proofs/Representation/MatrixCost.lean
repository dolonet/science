import MatrixShape
import GuardTime
import TrialTime

namespace Andreev.Bit

open DG285.Membership.FieldInput

variable {I J : Type*} {A : Type} [Fintype A] {x : I → List A}
  {r : I → RawMatrix} {t : I → MatrixData}

/-- Access to the four raw parts. Neither the matrix order nor any
arithmetic tables are assumed available. -/
structure MatrixCost (x : I → List A) (r : I → RawMatrix) : Prop where
  base : WordTime x (fun i => marks (r i).p)
  degree : WordTime x (fun i => marks (r i).d)
  lower : WordTime x (fun i => (r i).lower)
  cells : WordTime x (fun i => (r i).cells)

theorem MatrixCost.reindex (h : MatrixCost x r) (s : J → I) :
    MatrixCost (fun j => x (s j)) (fun j => r (s j)) :=
  ⟨h.base.reindex s,h.degree.reindex s,h.lower.reindex s,h.cells.reindex s⟩

theorem MatrixCost.shaped (h : MatrixCost x r) :
    WordTime x (fun i => [truthBit (r i).shaped]) := by
  have good := h.base.prime.two (WordTime.validArray h.degree h.base h.lower) (· && ·)
  have size := h.cells.trans (WordTime.length _)
  have capped := h.base.cappedPow h.degree size
  refine (good.two (size.equal (capped.mul capped)) (· && ·)).congr (fun _ => rfl) ?_
  intro i
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  have same (a n : ℕ) : n = min (n + 1) a * min (n + 1) a ↔ n = a^2 := by
    rw [pow_two]
    by_cases h : a ≤ n+1
    · rw [min_eq_right h]
    · rw [min_eq_left (Nat.le_of_not_ge h)]
      have := Nat.le_mul_self (n+1)
      have := Nat.le_mul_self a
      omega
  simp only [Bool.and_eq_true,decide_eq_true_eq,same,truthBit_iff,RawMatrix.shaped,and_assoc]

theorem MatrixCost.order (h : MatrixCost x (fun i => (t i).raw)) :
    WordTime x (fun i => marks (Q (t i).f)) := by
  have size := h.cells.trans (WordTime.length _)
  refine (h.base.cappedPow h.degree size).congr (fun _ => rfl) ?_
  intro i
  simp only [MatrixData.raw,List.length_ofFn]
  exact congrArg marks (min_eq_right ((Nat.le_mul_self _).trans (Nat.le_succ _)))

theorem MatrixCost.modulus (h : MatrixCost x (fun i => (t i).raw)) :
    PolyCost x (fun i => (t i).f) :=
  PolyCost.ofMonic (fun i => (t i).hm) h.base h.degree h.lower

#print axioms MatrixCost.reindex
#print axioms MatrixCost.shaped
#print axioms MatrixCost.order
#print axioms MatrixCost.modulus

end Andreev.Bit
