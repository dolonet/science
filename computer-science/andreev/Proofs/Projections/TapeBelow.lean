import TraceControls
import RecoverCoeffs
import NetTime

namespace Andreev.Bit

open DG29.TraceControls Andreev.Projection Polynomial

private theorem mem_degreeLT_succ {K : Type} [Field K] {p : Polynomial K} {k : ℕ} :
    p ∈ degreeLT K (k + 1) ↔ p.natDegree ≤ k := by
  rw [mem_degreeLT, ← Nat.lt_succ_iff]
  by_cases hp : p = 0
  · rw [hp, degree_zero, natDegree_zero]
    exact iff_of_true (WithBot.bot_lt_coe _) (Nat.zero_lt_succ _)
  · exact (natDegree_lt_iff_degree_lt hp).symm

/-- A positive coefficient count and its predecessor bound the same polynomials. -/
def belowEquiv (K : Type) [Field K] (n k : ℕ) (size : n = k + 1) :
    Poly K n ≃ BoundedPolynomial K k where
  toFun p := ⟨p.val, mem_degreeLT_succ.mp (size ▸ p.property)⟩
  invFun p := ⟨p.val, size.symm ▸ mem_degreeLT_succ.mpr p.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem tapeBelow {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {K : I → Type} [∀ i, Field (K i)] {f : ∀ i, Numbering (K i)}
    {n k : I → ℕ} (size : ∀ i, n i = k i + 1) (U : ∀ i, Poly (K i) (n i)) :
    WordTime x (fun i => bitTape (f i).elem (belowEquiv (K i) (n i) (k i) (size i) (U i))) ↔
      MapTime x (fun i => Numbering.fin (n i)) f (fun i j => (U i).val.coeff j.val) := by
  have count : n = fun i => k i + 1 := funext size
  subst n
  exact bitTape_time_iff (P := fun i => belowEquiv (K i) _ _ (size i) (U i))

#print axioms Andreev.Bit.belowEquiv
#print axioms Andreev.Bit.tapeBelow

end Andreev.Bit
