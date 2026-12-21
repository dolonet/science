import BooleanChecks

namespace Andreev.VNP

noncomputable section

open scoped Classical

variable {A : Type}

def mark (a : A) (b : A) : Bool := decide (a = b)

@[simp] theorem mark_true (a b : A) : mark a b = true ↔ a = b :=
  decide_eq_true_iff (a = b)

theorem mark_injective : Function.Injective (mark (A := A)) := by
  intro a b h
  exact (mark_true a b).mp (congrFun h b |>.trans ((mark_true b b).mpr rfl))

theorem mark_valid [Fintype A] :
    Checks id (1 + Fintype.card A * (1 + Fintype.card A * 3 + 1))
      (Set.range (mark (A := A))) := by
  have bit (a b : A) : Checks id 2 (fun w : A → Bool => w b = true ↔ a = b) := by
    by_cases h : a = b
    · exact ((Checks.bit b).mono (by decide : 0 ≤ 2)).congr (fun w => by simp [h])
    · exact ((Checks.bit b).not.mono (by decide : 0 + 1 ≤ 2)).congr
        (fun w => by simp [h])
  refine (Checks.any (fun a => Checks.all (bit a))).congr (fun w => ?_)
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, funext fun b => ?_⟩
    exact Bool.eq_iff_iff.mpr ((mark_true a b).trans (h b).symm)
  · rintro ⟨a, rfl⟩
    exact ⟨a, mark_true a⟩

#print axioms Andreev.VNP.mark_true
#print axioms Andreev.VNP.mark_injective
#print axioms Andreev.VNP.mark_valid

end

end Andreev.VNP
