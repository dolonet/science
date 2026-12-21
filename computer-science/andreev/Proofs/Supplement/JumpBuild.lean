import JumpCore
import JumpShift
import JumpMonic
import LinearTable

namespace Andreev.Trace.Jump

open Polynomial FiniteDimensional Andreev.CubicFiber

variable {K I J T : Type} [Field K] [Fintype K] [Fintype I] [Fintype J] [Fintype T]

/-- The trace degree bound stays below the field order, even at equality. -/
theorem degree_bound_lt_order {p h c : ℕ} (hp : 1 < p) (hh : 2 ≤ h)
    (hc : c ≤ p ^ ((h-1)/2)) : c < p ^ h :=
  hc.trans_lt (Nat.pow_lt_pow_right hp (by omega))

/-- Use a fraction basis without assuming any estimates on orbit sizes. -/
theorem from_basis [Nonempty T] {p h u D : ℕ} [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] (x : T → K) (hx : Function.Injective x)
    (U : Submodule (ZMod p) (T → Fin u → ZMod p))
    (const : ∀ y, (fun _ : T => y) ∈ U) (hn : 0 < finrank (ZMod p) U)
    (hq : Fintype.card K = p^h) (hh : 2 ≤ h)
    (hc : 3 * finrank (ZMod p) U + Fintype.card T ≤ p^((h-1)/2))
    (hD : D+1 = (p-1)*(3 * finrank (ZMod p) U + Fintype.card T))
    (η ℓ : K →ₗ[ZMod p] (Fin u → ZMod p)) (he : ∀ z, η (z^p-z) = ℓ z)
    (f : Fin (finrank (ZMod p) U) → Fraction x ℓ U)
    (hf : Function.Injective (Fraction.q ∘ f))
    (g : (Fin (finrank (ZMod p) U) → ZMod p) ≃ ↥U)
    (hg : ∀ a, (g a).val = ∑ i, a i • (f i).col) :
    Nonempty (Core p h D x U) := by
  let n := finrank (ZMod p) U
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hlt : 3 * n + Fintype.card T < Fintype.card K :=
    hq ▸ degree_bound_lt_order (Fact.out : p.Prime).one_lt hh hc
  let Q : Fin n → K[X] := Fraction.q ∘ f
  let W : Fin n → K[X] := Fraction.w ∘ f
  have hmon (i : Fin n) : (Q i).Monic := (f i).monic
  have hir (i : Fin n) : Irreducible (Q i) := (f i).irred
  have hd (i : Fin n) : (Q i).natDegree = 3 := (f i).degree
  have hreg (i : Fin n) (a : K) : (Q i).eval a ≠ 0 := by
    intro hz
    have heq : X - Polynomial.C a = Q i :=
      eq_of_monic_of_associated (monic_X_sub_C a) (hmon i)
        ((irreducible_X_sub_C a).associated_of_dvd (hir i) ((dvd_iff_isRoot).mpr hz))
    have hdeg := congrArg natDegree heq
    rw [natDegree_X_sub_C, hd] at hdeg
    contradiction
  obtain ⟨B, M, C, st, agree, nz, ratio, _, value⟩ :=
    exact_build_storage x hx Q W hmon hir hd hf (fun i => (f i).num) hreg
  have hC : C.natDegree = 3 * n + Fintype.card T := by
    rw [st.cdeg, Fintype.card_fin]
  have hsmall : M.natDegree < C.natDegree := by
    rw [st.mdeg, Fintype.card_fin, hC]
    exact Nat.lt_add_of_pos_right Fintype.card_pos
  have hdegree : D+1 = (p-1)*C.natDegree := by rw [hC]; exact hD
  have hmonic := storage_monic st (hC ▸ hlt) x W nz ratio value
  obtain ⟨e, heq⟩ := st.code_equiv Fintype.card_pos hq hh (hC ▸ hc) hdegree
  refine ⟨⟨M, C, hmonic, hsmall, hdegree, agree, fun t => nz (x t),
    η, ℓ, he, const, g.symm.trans e, ?_⟩⟩
  intro v t
  obtain ⟨a, rfl⟩ := g.surjective v
  rw [Equiv.trans_apply, Equiv.symm_apply_apply,
    read_storage x Q W B M C agree (fun t => nz (x t)) (fun i t => ratio i (x t))
      η ℓ he a _ (heq a) t, hg, Finset.sum_apply]
  rfl

/-- The exact linear encoding supplies the core data for the cap jump. -/
theorem build_core [Nonempty T] {p h u D : ℕ} [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K]
    (x : T → K) (hx : Function.Injective x) (l : SideData (I := I) x)
    (r : SideData (I := J) x) (hq : Fintype.card K = p^h) (hu : 0 < u) (huh : u < h)
    (hc : 3 * finrank (ZMod p) (labels (ZMod p) (Fin u → ZMod p) l.i r.i) +
      Fintype.card T ≤ p^((h-1)/2))
    (hD : D+1 = (p-1)*(3 * finrank (ZMod p) (labels (ZMod p) (Fin u → ZMod p) l.i r.i) +
      Fintype.card T)) :
    Nonempty (Core p h D x (labels (ZMod p) (Fin u → ZMod p) l.i r.i)) := by
  let U := labels (ZMod p) (Fin u → ZMod p) l.i r.i
  let n := finrank (ZMod p) U
  have hn : 0 < n := (label_dim (ZMod p) hu l.i r.i).1
  have hh : 2 ≤ h := by omega
  have hlt : 3 * n + Fintype.card T < Fintype.card K :=
    hq ▸ degree_bound_lt_order (Fact.out : p.Prime).one_lt hh hc
  obtain ⟨η, ℓ, hs, he⟩ := read_map hq huh
  obtain ⟨f, hf, g, hg⟩ := fraction_basis l r ℓ hs
    ((Nat.le_add_right _ _).trans hlt.le)
  exact from_basis x hx U (const_mem_labels l.i r.i) hn hq hh hc hD η ℓ he f hf g hg

#print axioms Andreev.Trace.Jump.from_basis
#print axioms Andreev.Trace.Jump.degree_bound_lt_order
#print axioms Andreev.Trace.Jump.build_core

end Andreev.Trace.Jump
