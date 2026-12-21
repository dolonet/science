import Andreev.Projection
import Mathlib.Data.Fintype.BigOperators

namespace Andreev.Cuts

/-- Count draws whose entries in the rows of `I` all lie in `J`. -/
theorem bad_draw {n : ℕ} (I J : Finset (Fin (6 * n))) (hi : I.card = 3 * n)
    (hj : J.card = 4 * n) :
    Fintype.card {f : Fin (6 * n) → Fin 6 → Fin (6 * n) //
      ∀ i ∈ I, ∀ b, f i b ∈ J} ≤ (4 * n) ^ (18 * n) * (6 * n) ^ (18 * n) := by
  let restrict : {f : Fin (6 * n) → Fin 6 → Fin (6 * n) //
      ∀ i ∈ I, ∀ b, f i b ∈ J} →
      (↥I → Fin 6 → ↥J) × (↥(Iᶜ) → Fin 6 → Fin (6 * n)) :=
    fun f => (fun i b => ⟨f.val i b, f.property i i.property b⟩,
      fun i b => f.val i b)
  have injective : Function.Injective restrict := by
    intro f g h
    apply Subtype.ext
    funext i b
    by_cases hI : i ∈ I
    · exact congrArg (fun p => (p.1 ⟨i, hI⟩ b).val) h
    · exact congrArg (fun p => p.2 ⟨i, Finset.mem_compl.mpr hI⟩ b) h
  have complement_card : (Iᶜ).card = 3 * n := by
    rw [Finset.card_compl, Fintype.card_fin, hi]
    omega
  have exponent_eq : 6 * (3 * n) = 18 * n := by omega
  have bound := Fintype.card_le_of_injective restrict injective
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    hi, hj, complement_card, ← pow_mul, exponent_eq] using bound

end Andreev.Cuts

#print axioms Andreev.Cuts.bad_draw
