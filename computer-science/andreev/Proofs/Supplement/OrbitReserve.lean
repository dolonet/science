import OrbitCore
import LabelReserve

namespace Andreev.Trace

open Polynomial FiniteDimensional Andreev.CubicFiber

/-- Preselect forbidden denominators before the greedy construction. -/
theorem orbit_avoiding {K I J T F Y : Type} [Field K] [Fintype K] [Fintype I] [Fintype J] [Fintype T]
    [Field F] [Algebra F K] [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    {x : T → K} (l : Andreev.Bit.OrbitRows (I := I) x) (r : Andreev.Bit.OrbitRows (I := J) x)
    (ℓ : K →ₗ[F] Y) (hs : Function.Surjective ℓ) (ban : Finset K[X])
    (room : 2 * (3 * (ban.card +
      finrank F (labels F Y l.i r.i)) + 4) ≤ Fintype.card K) :
    let U := labels F Y l.i r.i
    ∃ f : Fin (finrank F U) → {z : Fraction x ℓ U // z.q ∉ ban},
      Function.Injective (fun i => (f i).val.q) ∧
      ∃ e : (Fin (finrank F U) → F) ≃ ↥U,
        ∀ b, (e b).val = ∑ i, b i • (f i).val.col := by
  classical
  intro U
  let A := {z : Fraction x ℓ U // z.q ∉ ban}
  let col (a : A) := a.val.col
  let den (a : A) := a.val.q
  apply greedy_basis U den col
  intro S hS
  have bound := Finset.card_union_le ban S
  have eq : col '' {a : A | den a ∉ S} = Fraction.col '' {z : Fraction x ℓ U | z.q ∉ ban ∪ S} := by
    ext _
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.val,fun h => (Finset.mem_union.mp h).elim a.property ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,fun h => ha (Finset.mem_union_left _ h)⟩,fun h => ha (Finset.mem_union_right _ h),rfl⟩
  rw [eq]
  change S.card < finrank F (labels F Y l.i r.i) at hS
  exact Jump.orbit_columns l r ℓ hs (ban ∪ S) (by omega)

#print axioms Andreev.Trace.orbit_avoiding

theorem orbit_discard (A : ℕ) :
    ∃ N : ℕ, ∀ {K I J T : Type} [Field K] [Fintype K] [Fintype I] [Fintype J] [Fintype T]
      [Nonempty T] {p h u : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
      {x : T → K} (l : Andreev.Bit.OrbitRows (I := I) x) (r : Andreev.Bit.OrbitRows (I := J) x)
      (ℓ : K →ₗ[ZMod p] (Fin u → ZMod p)) (_ : Function.Surjective ℓ)
      (_ : Fintype.card K = p^h) (_ : N ≤ Fintype.card K) (_ : 0 < u) (_ : u < h)
      (_ : (Fintype.card T : ℝ) ≤ A * Real.sqrt (Fintype.card K))
      (B C : Finset K[X]) (_ : B.card ≤ (h-1)*Fintype.card T) (_ : C.card ≤ (h-1)*Fintype.card T),
      let U := labels (ZMod p) (Fin u → ZMod p) l.i r.i
      ∃ f : Fin (finrank (ZMod p) U) → {z : Fraction x ℓ U // z.q ∉ B ∧ z.q ∉ C},
        Function.Injective (fun i => (f i).val.q) ∧
        ∃ e : (Fin (finrank (ZMod p) U) → ZMod p) ≃ ↥U,
          ∀ b, (e b).val = ∑ i, b i • (f i).val.col := by
  classical
  obtain ⟨N,hn⟩ := reserve (8*A)
  refine ⟨N,?_⟩
  intro K I J T _ _ _ _ _ _ p h u _ _ x l r ℓ hs hq large hu huh hm B C hb hc U
  have room := hn (m := 8*Fintype.card T) (Fact.out : p.Prime).two_le hq large (by
    push_cast
    linarith)
  have he : (h-1) * (8 * Fintype.card T) = 8 * ((h-1)*Fintype.card T) := by ring
  rw [he] at room
  have dim := (label_dim (ZMod p) hu l.i r.i).2.trans
    (Nat.mul_le_mul_right (Fintype.card T) (show u ≤ h-1 by omega))
  have b := Finset.card_union_le B C
  obtain ⟨f,hf,g,hg⟩ := orbit_avoiding l r ℓ hs (B ∪ C) (by
    have := Fintype.card_pos (α := T)
    refine le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.add_le_add_left dim _)) 4)) ?_
    omega)
  exact ⟨fun i => ⟨(f i).val,fun h => (f i).property (Finset.mem_union_left _ h),
    fun h => (f i).property (Finset.mem_union_right _ h)⟩,hf,g,hg⟩

#print axioms Andreev.Trace.orbit_discard

end Andreev.Trace
