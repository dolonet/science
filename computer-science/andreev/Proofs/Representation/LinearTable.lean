import LabelDim
import GreedyBasis
import ReadMap
import SideSpan
import DigitTable

namespace Andreev.Trace

open Polynomial FiniteDimensional Andreev.CubicFiber

variable {K I J T : Type} [Field K] [Fintype K] [Fintype I] [Fintype J] [Fintype T]

/-- The basis uses each monic denominator at most once across both sides. -/
theorem fraction_basis {F Y : Type} [Field F] [Algebra F K] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F Y] {x : T → K} (l : SideData (I := I) x) (r : SideData (I := J) x)
    (ℓ : K →ₗ[F] Y) (hs : Function.Surjective ℓ)
    (hb : 3 * finrank F (labels F Y l.i r.i) ≤ Fintype.card K) :
    let U := labels F Y l.i r.i
    ∃ f : Fin (finrank F U) → Fraction x ℓ U, Function.Injective (Fraction.q ∘ f) ∧
      ∃ e : (Fin (finrank F U) → F) ≃ ↥U,
        ∀ b, (e b).val = ∑ i, b i • (f i).col := by
  intro U
  apply greedy_basis U Fraction.q Fraction.col
  intro S hS
  have hn : 3 * S.card ≤ Fintype.card K := (Nat.mul_le_mul_left 3 hS.le).trans hb
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨z,_,rfl⟩
    exact z.mem
  · exact sup_le (side_span l ℓ hs U le_sup_left S (enough_cubics l hn))
      (side_span r ℓ hs U le_sup_right S (enough_cubics r hn))

#print axioms fraction_basis

/-- The linear encoding at any sufficient upper bound c on the cleared degree.
In particular one may take three times the label dimension plus the number of rows. -/
theorem linear_table [Nonempty T] {p h u c k : ℕ} [Fact p.Prime] [CharP K p]
    (x : T → K) (hx : Function.Injective x) (l : SideData (I := I) x) (r : SideData (I := J) x)
    (hq : Fintype.card K = p^h) (hu : 0 < u) (huh : u < h)
    (hn : 3 * finrank (ZMod p) (labels (ZMod p) (Fin u → ZMod p) l.i r.i) + Fintype.card T ≤ c)
    (hc : c ≤ p^((h-1)/2)) (hk : (p-1)*c ≤ k+1)
    (hroom : h*((p-1)*c) + Fintype.card T + k ≤ Fintype.card K) :
    ∃ (S : K → Set K) (read : T → K → (Fin u → ZMod p))
      (e : ↥(labels (ZMod p) (Fin u → ZMod p) l.i r.i) ≃
        {P : K[X] // P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ S z}),
      ∀ a t, read t ((e a).val.eval (x t)) = a.val t := by
  letI : Algebra (ZMod p) K := ZMod.algebra _ _
  let U := labels (ZMod p) (Fin u → ZMod p) l.i r.i
  let n := finrank (ZMod p) U
  have hn' : 3 * n + Fintype.card T ≤ c := hn
  have hnpos : 0 < n := (label_dim (ZMod p) hu l.i r.i).1
  letI : Nonempty (Fin n) := ⟨⟨0,hnpos⟩⟩
  have hcq : c ≤ Fintype.card K := hc.trans
    ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega : (h-1)/2 ≤ h)).trans hq.ge)
  obtain ⟨η,ℓ,hs,he⟩ := read_map hq huh
  obtain ⟨f,hin,g,hg⟩ := fraction_basis l r ℓ hs
    ((Nat.le_add_right _ _).trans (hn.trans hcq))
  have hub : 3 * Fintype.card (Fin n) + Fintype.card T ≤ c := by
    rwa [Fintype.card_fin]
  have hmul := Nat.mul_le_mul_left (p-1) hub
  obtain ⟨S,read,d,hd⟩ := digit_table (I := Fin n) x hx (Fraction.q ∘ f) (Fraction.w ∘ f)
    (fun i => (f i).monic) (fun i => (f i).irred) (fun i => (f i).degree) hin
    (fun i => (f i).num) (fun i => (f i).regular) η ℓ he hq (by omega)
    (hub.trans hc) (hmul.trans hk)
    ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left h hmul) _) _).trans hroom)
  refine ⟨S,read,g.symm.trans d,?_⟩
  intro a t
  obtain ⟨b,rfl⟩ := g.surjective a
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, hd, hg, Finset.sum_apply]
  rfl

#print axioms linear_table

end Andreev.Trace
