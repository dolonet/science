import PairedTraceTime
import DenseTrace
import PassSample

namespace Andreev.Bit

open Polynomial Andreev.Comparison Andreev.Digits Andreev.CubicFiber Multiplicative

universe u

variable {I : Type u} {A : Type} {K E T : I → Type}
  [∀ i, Field (K i)] [∀ i, Field (E i)] [∀ i, Fintype (K i)]
  [∀ i, Fintype (E i)] [∀ i, Fintype (T i)] [Fintype A]
  {ι : ∀ i, K i →+* E i} {y : ∀ i, T i → K i} {e : ∀ i, T i}
  {V : ∀ i, Submodule (ZMod 3) (T i → ZMod 3)}
  {b : I → ZMod 3} {U : ∀ i, Finset (K i)} {D : I → ℕ}
  {x : I → List A} {k : ∀ i, Numbering (K i)} {t : ∀ i, Numbering (T i)}
  {z : ∀ i, Numbering (E i)}
  {χ : ∀ i, (E i)ˣ →* Multiplicative (ZMod 3)} {g : ∀ i, (E i)ˣ}
  {B : ∀ i, FactorBasis (ι i ∘ y i) (e i) (V i) (χ i)}

/-- The non-split trace admits uniform forward evaluation on a test set. -/
theorem TraceTime.thinPaired (small : SizeTime x k) (field : FieldTime x z)
    (embed : MapTime x k z (fun i a => ι i a)) (rows : SizeTime x t)
    (addr : MapTime x t k y) (anchor : ValueTime x t e)
    (basis : FactorTime x z B) (char : CharTime x z χ)
    (unit : ValueTime x z (fun i => (g i : E i))) (label : ∀ i, toAdd (χ i (g i)) = b i)
    (hE : ∀ i, Fintype.card (E i) = Fintype.card (K i) ^ 2)
    (hq : ∀ i, Fintype.card (K i) % 3 = 2)
    (hg : ∀ i, g i ≠ (g i)⁻¹)
    (hgi : ∀ i, g i ^ Fintype.card (K i) = (g i)⁻¹)
    (h₂ : ∀ i, (2 : E i) ≠ 0)
    (hD : ∀ i : I, 0 < D i) (hn : ∀ i : I, 6 * (B i).n ≤ D i)
    (hsmall : ∀ i, (200 : ℝ) * (D i : ℝ) ≤ Real.sqrt (Fintype.card (K i)))
    (test : ∀ i, Andreev.Network.TestRows (ι i) (D i) (U i)) :
    ∃ a : ∀ i, TraceData (ι i) (y i) (e i) (V i) (b i) (U i) (D i),
      TraceTime x k z t a := by
  have paired : ∀ i, ∃ (W : Polynomial (K i)) (σ : E i →+* E i),
      (∀ a, σ a = a ^ Fintype.card (K i)) ∧ W.map (ι i) = (B i).conjugateProduct σ ∧
        ExactTrace (ι i) (y i) (e i) (V i) (χ i) W (g i) (U i) (D i)
          (B i) nonsplitDigitEquiv (fun d =>
            plus ((B i).conjugateFactor σ) (g i) (pairedDigit d) +
              minus ((B i).conjugateFactor σ) (g i) (pairedDigit d)) := by
    intro i
    have readout (R : Finset (K i)) (dense : 2 * Fintype.card (K i) ≤ 3 * R.card) :=
      exact_nonsplit_readout (ι i) (hE i) (hq i) (B i) (g i) (hg i) (hgi i) (h₂ i)
        R (D i) (hD i) (hn i) (hsmall i) dense
    have full : 2 * Fintype.card (K i) ≤ 3 * (Finset.univ : Finset (K i)).card := by
      rw [Finset.card_univ]
      omega
    obtain ⟨W, degree, _, _, σ, pow, mapW, _⟩ := readout Finset.univ full
    refine ⟨W, σ, pow, mapW, exact_of_dense ?_ (test i W degree (g i) (y i (e i)))⟩
    intro R dense
    obtain ⟨W', _, _, _, σ', pow', mapW', trace⟩ := readout R dense
    have sameFrobenius : σ' = σ := RingHom.ext fun a => (pow' a).trans (pow a).symm
    subst σ'
    have sameProduct : W' = W :=
      Polynomial.map_injective (ι i) (ι i).injective (mapW'.trans mapW.symm)
    simpa only [sameProduct] using trace
  choose W σ pow mapW trace using paired
  have inv (i : I) : Function.Involutive (σ i) := by
    intro a
    rw [pow, pow, ← pow_mul, ← pow_two, ← hE, FiniteField.pow_card]
  have order := small.order
  have factors := basis.conjugate field order σ pow inv
  have products := field.productValues ((SizeTime.fin basis.count).prod SizeTime.flag) factors
  refine TraceTime.ofExact small field embed rows addr anchor basis char unit label
    (products.descend small field.size embed mapW) nonsplitDigitEquiv _ trace ?_
  intro J G _ w s d env digits
  exact (basis.pull s env).pairValues (field.pull s env) (env.trans (order.reindex s))
    (fun j => σ (s j)) (fun j => pow (s j)) (fun j => inv (s j)) (unit.pull s env) digits

#print axioms Andreev.Bit.TraceTime.thinPaired

end Andreev.Bit
