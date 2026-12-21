import WitnessCost
import BooleanVerifier
import WeightedLabels

namespace Andreev.VNP

open DG29.NW DG285.HCVerifier Andreev.Projection Andreev.Network Andreev.Bit
open scoped Classical

variable {V R : Type} [Field R]

def closedRead (_ : Unit) : Empty → Bool := Empty.elim

theorem witness_room {s k : ℕ} {p : MvPolynomial V R}
    (h : HasSum closedRead s (fun _ => p)) (K : Type) [Field K] [Fintype K]
    (below : k < Fintype.card K)
    (room : (48504000000 : ℝ) * (s + 3 : ℕ) ≤ pointBound (Fintype.card K) k) :
    IsProjection (nisanWigderson K R k) p := by
  obtain ⟨Z, hz, f, a, sz, ha, e⟩ := h
  let b := Fintype.equivFin Z
  let u := (Equiv.emptySum Empty Z).trans b
  obtain ⟨m, c, hm, hc⟩ := compile_boolean u f
  obtain ⟨t⟩ := point_field (s := s+3) (by omega) c (by omega) K below room
  have hp := weighted_labels c t (fun i => a (b.symm i)) (fun i => ha _)
  have he : (∑ x : Fin (Fintype.card Z) → Bool, if c.accepted x then
      ∏ i, a (b.symm i) (x i) else 0) = p := by
    refine Eq.trans ?_ (e ())
    refine Fintype.sum_equiv (Equiv.arrowCongr b.symm (Equiv.refl Bool)) _ _ ?_
    intro x
    have hu : Sum.elim (closedRead ()) ((Equiv.arrowCongr b.symm (Equiv.refl Bool)) x) =
        x ∘ u := by
      funext i
      cases i with
      | inl v => exact Empty.elim v
      | inr z => rfl
    simp only [hu, ← hc]
    split
    · exact Fintype.prod_equiv b.symm _ _ fun i => by
        simp [Equiv.arrowCongr_apply]
    · rfl
  rwa [he] at hp

private theorem cube_room (s : ℕ) : s+3 ≤ 512 * (s+1)^3 := by
  have := Nat.le_self_pow (by decide : 3 ≠ 0) (s+1)
  omega

/-- A polynomial budget of weighted Boolean verifiers suffices in any degree window. -/
theorem witness_window {A : ℕ → Type} {p : ∀ i, MvPolynomial (A i) R}
    {B d : ℕ} (h : ∀ i, HasSum closedRead (B*(i+1)^d) (fun _ => p i))
    (K : ℕ → Type) [∀ j, Field (K j)] [∀ j, Fintype (K j)]
    {k : ℕ → ℕ} (below : ∀ j, k (Fintype.card (K j)) < Fintype.card (K j))
    (idx : ∀ j, j ≤ Fintype.card (K j))
    (w : DegreeWindow (fun j => Fintype.card (K j)) k) :
    PProjection (fun j => nisanWigderson (K j) R (k (Fintype.card (K j)))) p := by
  obtain ⟨C, t, hw⟩ := window_indices idx w
  refine ⟨C*(B+1)^t, d*t, fun i => ?_⟩
  let s := B*(i+1)^d
  obtain ⟨j, hj, hr⟩ := hw s
  refine ⟨j, hj.trans ?_, witness_room (h i) (K j) (below j) (le_trans ?_ hr)⟩
  · have hpos : 0 < (i+1)^d := pow_pos (by omega) _
    have hb : s+1 ≤ (B+1)*(i+1)^d := by rw [add_mul, one_mul]; dsimp [s]; omega
    rw [pow_mul, mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb t)
  · change (48504000000 : ℝ) * ((s+3 : ℕ) : ℝ) ≤ _
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact_mod_cast (show s+3 ≤ 512 * (s+1)^3 from cube_room s)

#print axioms witness_room
#print axioms witness_window

end Andreev.VNP
