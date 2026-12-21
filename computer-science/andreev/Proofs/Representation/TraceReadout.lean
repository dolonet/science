import TraceBijection
import SplitDigits
import PairedDigits
import LabelChart

/-! Composition of the three equivalences on a given system of rows. -/

namespace Andreev.Digits

open Polynomial Multiplicative Andreev.CubicFiber DG285.Sign
open scoped BigOperators

variable {K E T : Type*} [Field K] [Field E] [Fintype K] [Fintype T]

/-- Every passing trace represents exactly one pinned array. For each
tested symbol, equality with zero in the array is readable without a sign. -/
def TraceReadout (ι : K →+* E) (x : T → K) (e : T)
    (V : Submodule (ZMod 3) (T → ZMod 3)) (χ : Eˣ →* Multiplicative (ZMod 3))
    (W : K[X]) (g : Eˣ) (rows : Finset K) (D : ℕ) : Prop :=
  ∃ F : {δ : T → ZMod 3 // δ ∈ V ∧ δ e = toAdd (χ g)} ≃
      {Z : K[X] // Pass ι W (x e) g rows D Z},
    ∀ δ t (u : Eˣ),
      ι ((F δ).val.eval (x t)) = ι (W.eval (x t)) * ((u : E) + ↑(u⁻¹ : Eˣ)) →
      (δ.val t = 0 ↔ toAdd (χ u) = 0)

/-- The passing trace also has the prescribed polynomial for its digits. -/
def ExactTrace (ι : K →+* E) (x : T → K) (e : T)
    (V : Submodule (ZMod 3) (T → ZMod 3)) (χ : Eˣ →* Multiplicative (ZMod 3))
    (W : K[X]) (g : Eˣ) (rows : Finset K) (D : ℕ)
    (B : FactorBasis (ι ∘ x) e V χ) (φ : Fin 3 ≃ ZMod 3)
    (S : (Fin B.n → Fin 3) → E[X]) : Prop :=
  ∃ F : {δ : T → ZMod 3 // δ ∈ V ∧ δ e = toAdd (χ g)} ≃
      {Z : K[X] // Pass ι W (x e) g rows D Z},
    (∀ δ t (u : Eˣ),
      ι ((F δ).val.eval (x t)) = ι (W.eval (x t)) * ((u : E) + ↑(u⁻¹ : Eˣ)) →
      (δ.val t = 0 ↔ toAdd (χ u) = 0)) ∧
    ∀ δ, ∃ c : Fin B.n → Fin 3,
      (∀ t, δ.val t = toAdd (χ g) + ∑ i, φ (c i) * toAdd (χ (B.val i t))) ∧
      (F δ).val.map ι = S c

theorem exact_of_digits (ι : K →+* E) (σ : E →+* E) (x : T → K) (e : T)
    (hσ : ∀ a : E, σ a = a ^ Fintype.card K)
    {V : Submodule (ZMod 3) (T → ZMod 3)} {χ : Eˣ →* Multiplicative (ZMod 3)}
    (B : FactorBasis (ι ∘ x) e V χ) (W : K[X]) (g : Eˣ) (ns : Prop)
    (hinv : ns → Function.Involutive σ) (hneg : ns → σ (g : E) = ↑(g⁻¹ : Eˣ))
    (hid : ¬ ns → σ = RingHom.id E)
    (hWzero : ∀ y : K, W.eval y ≠ 0) (hWe : W.eval (x e) = 1) (hg : g ≠ g⁻¹)
    (h₂ : (2 : E) ≠ 0) (rows : Finset K) (D : ℕ) (hD : 0 < D)
    (hW : W.natDegree ≤ D) (hn : 6 * B.n ≤ D)
    (hsmall : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt (Fintype.card K))
    (hsize : 2 * Fintype.card K ≤ 3 * rows.card)
    (φ : Fin 3 ≃ ZMod 3)
    (S : (Fin B.n → Fin 3) → E[X])
    (hcode : ∃ f : (Fin B.n → Fin 3) ≃ OrderedProducts (W.map ι) (ι (x e)) g σ ns,
      (∀ c, (f c).p + (f c).m = S c) ∧
      ∀ c, ((f c).p + (f c).m).natDegree ≤ 6 * B.n ∧
        ∀ t, Reads χ (f c).p (W.map ι) (ι (x t)) (toAdd (χ g) +
          ∑ i, φ (c i) * toAdd (χ (B.val i t)))) :
    ExactTrace ι x e V χ W g rows D B φ S := by
  obtain ⟨f, hsum, hf⟩ := hcode
  obtain ⟨chart, hc⟩ := exists_label_chart B (toAdd (χ g)) φ
  have htrace (p : OrderedProducts (W.map ι) (ι (x e)) g σ ns) :
      (p.p + p.m).natDegree ≤ D := by
    obtain ⟨c, rfl⟩ := f.surjective p
    exact (hf c).1.trans hn
  obtain ⟨tr, ht⟩ := exists_trace_bijection ι σ hσ W (x e) g ns hinv hneg hid hWzero
    hWe hg h₂ rows D hD hW hsmall hsize htrace
  refine ⟨chart.symm.trans (f.trans tr), ?_, ?_⟩
  · intro δ t u htest
    obtain ⟨c, rfl⟩ := chart.surjective δ
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at htest
    let r : Roots (W.map ι) ((tr (f c)).val.map ι) :=
      ⟨(f c).p, (f c).m, (ht _).symm, (f c).product⟩
    have hw (s : T) : (W.map ι).eval ((ι ∘ x) s) ≠ 0 := by
      rw [Function.comp_apply, eval_map, eval₂_hom]
      exact (map_ne_zero_iff ι ι.injective).mpr (hWzero _)
    have he : r.difference χ (ι ∘ x) hw t = (chart c).val t := by
      rw [hc]
      exact Reads.unique (χ := χ) (P := (f c).p) (W := W.map ι) (x := ι (x t))
        ⟨r.ratio _ (hw t), rfl, rfl⟩ ((hf c).2 t)
    rw [← he]
    have hr := r.local_difference χ (ι ∘ x) hw t u (by
      simp only [Function.comp_apply, eval_map, eval₂_hom]
      exact htest)
    rcases hr with h | h <;> simp [h]
  · intro δ
    obtain ⟨c, rfl⟩ := chart.surjective δ
    refine ⟨c, hc c, ?_⟩
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (ht (f c)).trans (hsum c)

theorem readout_of_digits (ι : K →+* E) (σ : E →+* E) (x : T → K) (e : T)
    (hσ : ∀ a : E, σ a = a ^ Fintype.card K)
    {V : Submodule (ZMod 3) (T → ZMod 3)} {χ : Eˣ →* Multiplicative (ZMod 3)}
    (B : FactorBasis (ι ∘ x) e V χ) (W : K[X]) (g : Eˣ) (ns : Prop)
    (hinv : ns → Function.Involutive σ) (hneg : ns → σ (g : E) = ↑(g⁻¹ : Eˣ))
    (hid : ¬ ns → σ = RingHom.id E)
    (hWzero : ∀ y : K, W.eval y ≠ 0) (hWe : W.eval (x e) = 1) (hg : g ≠ g⁻¹)
    (h₂ : (2 : E) ≠ 0) (rows : Finset K) (D : ℕ) (hD : 0 < D)
    (hW : W.natDegree ≤ D) (hn : 6 * B.n ≤ D)
    (hsmall : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt (Fintype.card K))
    (hsize : 2 * Fintype.card K ≤ 3 * rows.card)
    (φ : Fin 3 ≃ ZMod 3)
    (hcode : ∃ f : (Fin B.n → Fin 3) ≃ OrderedProducts (W.map ι) (ι (x e)) g σ ns,
      ∀ c, ((f c).p + (f c).m).natDegree ≤ 6 * B.n ∧
        ∀ t, Reads χ (f c).p (W.map ι) (ι (x t)) (toAdd (χ g) +
          ∑ i, φ (c i) * toAdd (χ (B.val i t)))) :
    TraceReadout ι x e V χ W g rows D := by
  obtain ⟨f, hf⟩ := hcode
  obtain ⟨F, hread, _⟩ := exact_of_digits ι σ x e hσ B W g ns hinv hneg hid
    hWzero hWe hg h₂ rows D hD hW hn hsmall hsize φ
    (fun c => (f c).p + (f c).m) ⟨f, fun _ => rfl, hf⟩
  exact ⟨F, hread⟩

#print axioms TraceReadout
#print axioms ExactTrace
#print axioms exact_of_digits
#print axioms readout_of_digits

end Andreev.Digits
