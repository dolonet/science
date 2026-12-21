import ImageSupport
import FactorVolume
import CutSwap

namespace Andreev.Cuts

open Andreev.Projection MvPolynomial

variable {V L W : Type} [Fintype V] [Fintype W]

noncomputable def words (F : Type) [Field F] (w : W → V → L) : MvPolynomial (V × L) F :=
  ∑ z, ∏ i, MvPolynomial.X (i, w z i)

theorem words_support (F : Type) [Field F] (w : W → V → L)
    (inj : Function.Injective w) (a : V × L →₀ ℕ) :
    a ∈ (words F w).support ↔ ∃ z, inputExponent (w z) = a := by
  classical
  have eq (z : W) : (∏ i, MvPolynomial.X (i, w z i) : MvPolynomial (V × L) F) =
      monomial (inputExponent (w z)) 1 := (monomial_sum_one _ _).symm
  simp only [words, eq]
  exact unit_support_of_injective (fun z => inputExponent (w z))
    (inputExponent_injective.comp inj) a

theorem words_card (F : Type) [Field F] (w : W → V → L) (inj : Function.Injective w) :
    (words F w).support.card = Fintype.card W := by
  classical
  have eq : (words F w).support = Finset.univ.image (inputExponent ∘ w) := by
    ext a
    simp [words_support F w inj, Function.comp_def]
  rw [eq, Finset.card_image_of_injective _ (inputExponent_injective.comp inj),
    Finset.card_univ]

variable {K F : Type} [Field K] [Fintype K] [Field F] {k : ℕ}

theorem graph_limit (w : W → V → L) (inj : Function.Injective w)
    (u : K × K → Factor F (V × L)) (eq : imageNW k u = words F w) :
    Fintype.card W ≤ Fintype.card K ^ (k+1) := by
  rw [← words_card F w inj, ← eq]
  exact image_card _ _

theorem row_limit [Fintype L] (w : W → V → L) (inj : Function.Injective w)
    (u : K × K → Factor F (V × L)) (eq : imageNW k u = words F w) (z : W) :
    Fintype.card V ≤ Fintype.card K := by
  have mem := (words_support F w inj _).mpr ⟨z, rfl⟩
  rw [← eq] at mem
  obtain ⟨p,hp⟩ := support_image _ _ _ mem
  rw [← volume_input (w z), ← hp, volume_amount]
  exact Finset.card_le_univ _

#print axioms words_support
#print axioms words_card
#print axioms graph_limit
#print axioms row_limit

end Andreev.Cuts
