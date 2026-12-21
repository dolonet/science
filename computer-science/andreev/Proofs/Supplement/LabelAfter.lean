import LabelDiscard
import LabelReserve

namespace Andreev.Trace

open Polynomial FiniteDimensional Andreev.CubicFiber

/-- Each side may discard up to (h−1)m denominators beforehand.
The resulting basis avoids both lists of discarded denominators. -/
theorem discard_beforehand (A : ℕ) :
    ∃ N : ℕ, ∀ {K I J T : Type} [Field K] [Fintype K] [Fintype I] [Fintype J] [Fintype T]
      [Nonempty T] {p h u : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
      {x : T → K} (l : SideData (I := I) x) (r : SideData (I := J) x)
      (ℓ : K →ₗ[ZMod p] (Fin u → ZMod p)) (_ : Function.Surjective ℓ)
      (_ : Fintype.card K = p^h) (_ : N ≤ Fintype.card K) (_ : 0 < u) (_ : u < h)
      (_ : Fintype.card I ≤ Fintype.card T) (_ : Fintype.card J ≤ Fintype.card T)
      (_ : (Fintype.card T : ℝ) ≤ A * Real.sqrt (Fintype.card K))
      (B C : Finset K[X]) (_ : B.card ≤ (h-1)*Fintype.card T) (_ : C.card ≤ (h-1)*Fintype.card T),
      let U := labels (ZMod p) (Fin u → ZMod p) l.i r.i
      ∃ f : Fin (finrank (ZMod p) U) → {z : Fraction x ℓ U // z.q ∉ B ∧ z.q ∉ C},
        Function.Injective (fun i => (f i).val.q) ∧
        ∃ e : (Fin (finrank (ZMod p) U) → ZMod p) ≃ ↥U,
          ∀ b, (e b).val = ∑ i, b i • (f i).val.col := by
  classical
  obtain ⟨N,hn⟩ := reserve (2*A)
  refine ⟨N,?_⟩
  intro K I J T _ _ _ _ _ _ p h u _ _ x l r ℓ hs hq large hu huh hl hr hm B C hb hc U
  have room := hn (m := 2*Fintype.card T) (Fact.out : p.Prime).two_le hq large (by
    push_cast
    linarith)
  have he : (h-1) * (2 * Fintype.card T) = 2 * ((h-1)*Fintype.card T) := by ring
  rw [he] at room
  have dim := (label_dim (ZMod p) hu l.i r.i).2.trans
    (Nat.mul_le_mul_right (Fintype.card T) (show u ≤ h-1 by omega))
  have b := Finset.card_union_le B C
  obtain ⟨f,hf,g,hg⟩ := avoiding_basis l r ℓ hs (B ∪ C) (by
    apply le_trans _ room
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add
    · have hmax := max_le hl hr
      omega
    · exact dim.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
  exact ⟨fun i => ⟨(f i).val,fun h => (f i).property (Finset.mem_union_left _ h),
    fun h => (f i).property (Finset.mem_union_right _ h)⟩,hf,g,hg⟩

#print axioms Andreev.Trace.discard_beforehand

end Andreev.Trace
