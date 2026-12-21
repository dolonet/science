import TableCompleteness
import BinaryNW

namespace Andreev.Bit

def InCoNP (L : List Bool → Prop) : Prop :=
  InNP (fun x => ¬L x)

def InModP (m : ℕ) (L : List Bool → Prop) : Prop :=
  ∃ G, InSharpP G ∧ ∀ x, L x ↔ ¬m ∣ G x

def CoNPComplete (L : List Bool → Prop) : Prop :=
  InCoNP L ∧ ∀ A, InCoNP A → ∃ f : List Bool → List Bool,
    WordTime id f ∧ ∀ x, A x ↔ L (f x)

def ModPComplete (m : ℕ) (L : List Bool → Prop) : Prop :=
  InModP m L ∧ ∀ A, InModP m A → ∃ f : List Bool → List Bool,
    WordTime id f ∧ ∀ x, A x ↔ L (f x)

/-- Bounded witness length ensures that the natural cardinality detects
existence on every binary input. -/
theorem matrixExists_iff_count_ne_zero {u : FieldScope} {nz : Bool} {k : ℕ → ℕ}
    (range : ∀ q, 1 < q → k q < q) (x : List Bool) :
    matrixExists u nz k x ↔ matrixCount u nz k x ≠ 0 := by
  have finite := boundedWitness_finite x.length (matrixWitness u nz k x)
    (fun _ hw => matrixWitness_length hw range)
  rw [matrixCount, Nat.card_ne_zero]
  exact ⟨fun ⟨w, hw⟩ => ⟨⟨⟨w, hw⟩⟩, finite⟩,
    fun ⟨⟨w⟩, _⟩ => ⟨w.val, w.property⟩⟩

/-- In characteristic zero, the zero language is the complement of the
matrix existence language. -/
theorem matrix_zero_coNP_complete (R : Type*) [Field R] [CharZero R]
    (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime)
    {k : ℕ → ℕ} (cap : WordTime marks (fun q => marks (k q)))
    (range : ∀ q, 1 < q → k q < q) (B : ℕ)
    (hk : ∀ q ≥ B, DG285.Plane.johnson q ≤ k q ∧ k q ≤ q / 3) :
    CoNPComplete (fun x => (matrixCount u false k x : R) = 0) := by
  classical
  have decision := (matrix_complete u hu false cap range B hk).1
  have nonzero (x : List Bool) :
      matrixExists u false k x ↔ (matrixCount u false k x : R) ≠ 0 :=
    (matrixExists_iff_count_ne_zero range x).trans Nat.cast_ne_zero.symm
  have lang : (fun x => (matrixCount u false k x : R) ≠ 0) = matrixExists u false k :=
    funext fun x => propext (nonzero x).symm
  refine ⟨?_, ?_⟩
  · simpa only [InCoNP, Ne, lang] using decision.1
  · intro A hA
    obtain ⟨f, time, correct⟩ := decision.2 (fun x => ¬A x) hA
    refine ⟨f, time, fun x => ?_⟩
    simpa only [Ne, not_not] using not_congr ((correct x).trans (nonzero (f x)))

/-- In positive characteristic, parsimonious reductions preserve the
count's nondivisibility by the characteristic. -/
theorem matrix_nonzero_modP_complete (R : Type*) [Field R] (ℓ : ℕ) [CharP R ℓ]
    (_hℓ : 0 < ℓ) (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime)
    {k : ℕ → ℕ} (cap : WordTime marks (fun q => marks (k q)))
    (range : ∀ q, 1 < q → k q < q) (B : ℕ)
    (hk : ∀ q ≥ B, DG285.Plane.johnson q ≤ k q ∧ k q ≤ q / 3) :
    ModPComplete ℓ (fun x => (matrixCount u false k x : R) ≠ 0) := by
  have counting := (matrix_complete u hu false cap range B hk).2
  have nonzero (x : List Bool) :
      (matrixCount u false k x : R) ≠ 0 ↔ ¬ℓ ∣ matrixCount u false k x :=
    not_congr (CharP.cast_eq_zero_iff R ℓ _)
  refine ⟨⟨_, counting.1, nonzero⟩, ?_⟩
  rintro A ⟨G, hG, hA⟩
  obtain ⟨f, time, correct⟩ := counting.2 G hG
  refine ⟨f, time, fun x => (hA x).trans ?_⟩
  rw [correct x]
  exact (nonzero (f x)).symm

#print axioms InCoNP
#print axioms InModP
#print axioms CoNPComplete
#print axioms ModPComplete
#print axioms matrixExists_iff_count_ne_zero
#print axioms matrix_zero_coNP_complete
#print axioms matrix_nonzero_modP_complete

end Andreev.Bit
