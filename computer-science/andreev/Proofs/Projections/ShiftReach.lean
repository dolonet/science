import ShiftOrbit

namespace Andreev.Direct

theorem shift_reach {d : ℕ} (a : Bits d) (P : Bits d → Prop) (start : P a)
    (step : ∀ x y, P x → Shift x y → P y) : ∀ z, P z := by
  -- Any prescribed initial segment of the low bits can be attained.
  have reachPrefix (n : ℕ) (z : Bits d) :
      ∃ x : Bits d, P x ∧ ∀ j : Fin d, j.val < n → x j = z j := by
    induction n generalizing z with
    | zero =>
      exact ⟨a, start, fun j hj => (Nat.not_lt_zero j.val hj).elim⟩
    | succ n ih =>
      let prior (i : Fin d) : Bool :=
        if h : i.val + 1 < d then z ⟨i.val + 1, h⟩ else false
      obtain ⟨x, hx, agree⟩ := ih prior
      let prev (j : Fin d) : Fin d :=
        ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le ..) j.isLt⟩
      let y (j : Fin d) : Bool := if j.val = 0 then z j else x (prev j)
      have move : Shift x y := by
        intro i j hij
        have nonzero : j.val ≠ 0 := by omega
        have index : prev j = i := by
          apply Fin.ext
          change j.val - 1 = i.val
          omega
        simp [y, nonzero, index]
      refine ⟨y, step x y hx move, ?_⟩
      intro j hj
      by_cases zero : j.val = 0
      · simp [y, zero]
      · let i := prev j
        have hij : j.val = i.val + 1 := by
          change j.val = j.val - 1 + 1
          omega
        have hi : i.val < n := by omega
        have hnext : i.val + 1 < d := hij ▸ j.isLt
        have index : (⟨i.val + 1, hnext⟩ : Fin d) = j := Fin.ext hij.symm
        rw [move i j hij, agree i hi]
        simp [prior, hnext, index]
  intro z
  obtain ⟨x, hx, agree⟩ := reachPrefix d z
  have eq : x = z := funext fun j => agree j j.isLt
  exact eq ▸ hx

theorem shift_rotation (d : ℕ) : ∃ f : Equiv.Perm (Bits d), ∀ x, Shift x (f x) := by
  refine ⟨Equiv.arrowCongr (finRotate d) (Equiv.refl Bool), ?_⟩
  intro x i j hij
  have forward : finRotate d i = j := by
    cases d with
    | zero => exact Fin.elim0 i
    | succ n =>
      have nonlast : i ≠ Fin.last n := by
        intro h
        have hi : i.val = n := congrArg Fin.val h
        omega
      exact Fin.ext ((coe_finRotate_of_ne_last nonlast).trans hij.symm)
  change x ((finRotate d).symm j) = x i
  rw [← forward, Equiv.symm_apply_apply]

end Andreev.Direct

#print axioms Andreev.Direct.shift_reach
#print axioms Andreev.Direct.shift_rotation
