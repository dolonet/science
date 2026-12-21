import SixCount
import SixSurvive
import SixLiterals

namespace Andreev.Six

/-- Keeping the skipped check would delete precisely the first projection. -/
theorem skipped_check :
    (∀ f, (∃ u, gate u = f ∧ skip u = false) ↔ f ≠ (fun x _ => x)) ∧
    Nat.card {f : Gate // ∃ u, gate u = f ∧ skip u = false} = 15 ∧
    (Finset.univ.filter (fun u : Fin 64 => skip u = false)).card = 32 :=
  ⟨permitted_iff decode_bijective.surjective,fifteen decode_bijective.surjective,skip_false_card⟩

#print axioms Andreev.Six.skipped_check

end Andreev.Six
