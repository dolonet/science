import FormValues
import CoordinateForms
import SelectSurjection

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {h p : I → ℕ} [∀ i, Fact (p i).Prime] [∀ i, CharP (K i) (p i)]
  [∀ i, Algebra (ZMod (p i)) (K i)]
  {z : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (ZMod (p i))}

/-- Find a pair whose pullback under the Artin--Schreier map is onto.
The inputs do not include a complement of the image of this map. -/
theorem FieldTime.readForms (field : FieldTime x z) (prime : FieldTime x f)
    (base : WordTime x (fun i => marks (p i))) (dim : WordTime x (fun i => marks (h i)))
    (e : ∀ i, K i ≃ₗ[ZMod (p i)] (Fin (h i) → ZMod (p i)))
    (coord : MatrixTime x z (fun i => Numbering.fin (h i)) f (fun i a j => e i a j))
    (hq : ∀ i, Fintype.card (K i) = p i ^ h i) (hh : ∀ i, 2 < h i) :
    ∃ η ℓ : ∀ i, K i →ₗ[ZMod (p i)] (Fin 2 → ZMod (p i)),
      (∀ i, Function.Surjective (ℓ i)) ∧ (∀ i a, η i (a ^ p i - a) = ℓ i a) ∧
      MapTime x z (fun i => (f i).two) (fun i a => η i a) ∧
      MapTime x z (fun i => (f i).two) (fun i a => ℓ i a) := by
  let g (i : I) (a : K i) := a ^ p i - a
  have asMap : MapTime x z z g := by
    refine MapTime.build _ field.size field.size ?_
    intro J B _ w s a env ha
    have fld := field.pull s env
    exact fld.sub (fld.pow ha (env.trans (base.reindex s))) ha
  have forms := coord.twoForms prime field.size dim
  have pairs := field.size.prod field.size
  have out := prime.size.two
  have prod := forms.precomposeRows pairs field.size out asMap
  have ex (i : I) : ∃ a : K i × K i, Function.Surjective (fun v => twoForms (e i) a (g i v)) := by
    obtain ⟨a, η, ℓ, hs, he, form⟩ := exists_form_pair (e i) (hq i) (hh i)
    refine ⟨a, ?_⟩
    have eq : (fun v => twoForms (e i) a (g i v)) = ℓ := by
      funext v
      rw [← he]
      exact funext fun j => (form _ j).symm
    rw [eq]
    exact hs
  obtain ⟨a, selected, onto⟩ := prod.firstOnto pairs field.size out ex
  choose η ℓ he form using fun i => form_pair_linear (e i) (a i)
  have eq (i : I) (v : K i) : η i v = twoForms (e i) (a i) v := funext (form i v)
  have eq' (i : I) (v : K i) : ℓ i v = twoForms (e i) (a i) (g i v) :=
    (he i v).symm.trans (eq i _)
  refine ⟨η, ℓ, ?_, he, ?_, ?_⟩
  · intro i
    change Function.Surjective (fun v => ℓ i v)
    simp only [eq']
    exact onto i
  · simp only [eq]
    exact forms.row field.size out selected
  · simp only [eq']
    exact prod.row field.size out selected

#print axioms FieldTime.readForms

end Andreev.Bit
