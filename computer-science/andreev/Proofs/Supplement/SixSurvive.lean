import SixRead
import Mathlib.SetTheory.Cardinal.Finite

namespace Andreev.Six

private theorem skip_false_iff (u : Fin 64) :
    skip u = false ↔
      gate u (!(shift (phi u)).1) (!(shift (phi u)).2) = (shift (phi u)).1 := by
  have entry := table_entry (phi u) true true
  change (phi u).val.testBit 5 =
    gate u (xor true (shift (phi u)).1) (xor true (shift (phi u)).2) at entry
  simp only [Bool.true_xor] at entry
  rw [skip_eq_phi_bits u]
  change xor (shift (phi u)).1 ((phi u).val.testBit 5) = false ↔ _
  rw [entry]
  exact (show ∀ i value : Bool, xor i value = false ↔ value = i by decide) _ _

theorem permitted_iff (full : Function.Surjective decode) (f : Gate) :
    (∃ u : Fin 64, gate u = f ∧ skip u = false) ↔ f ≠ (fun x _ => x) := by
  constructor
  · rintro ⟨u, rfl, hu⟩ h
    have test := (skip_false_iff u).mp hu
    rw [h] at test
    exact (Bool.not_eq_self _).mp test
  · intro hf
    have disagreement : ∃ x y : Bool, f x y ≠ x := by
      by_contra h
      push_neg at h
      exact hf (funext fun x => funext (h x))
    obtain ⟨x, y, hxy⟩ := disagreement
    obtain ⟨u, hu⟩ := full ((!x, !y), f)
    have shifts : shift (phi u) = (!x, !y) := congrArg Prod.fst hu
    have output : gate u = f := congrArg Prod.snd hu
    refine ⟨u, output, (skip_false_iff u).mpr ?_⟩
    rw [shifts, output]
    simpa using (Bool.not_eq_not (a := f x y) (b := !x)).mp (by simpa using hxy)

theorem fifteen (full : Function.Surjective decode) :
    Nat.card {f : Gate // ∃ u : Fin 64, gate u = f ∧ skip u = false} = 15 := by
  let e := Equiv.subtypeEquivRight (permitted_iff full)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

end Andreev.Six

#print axioms Andreev.Six.permitted_iff
#print axioms Andreev.Six.fifteen
