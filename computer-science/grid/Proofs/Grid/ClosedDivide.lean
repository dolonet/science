import Grid.ClosedFlag

/-! Division by a positive word lowers to repeated subtraction, using a
persistent divisor and separate transient comparison slots. The quotient
and remainder satisfy the actual natural-number division identities. -/
namespace Grid.Closed.Register
open Code Macro CircuitTape

structure Division (r : ℕ) where
  slot : Fin 7 → Fin r
  distinct : Function.Injective slot

namespace Division

abbrev q (d : Division r) := d.slot 0
abbrev rem (d : Division r) := d.slot 1
abbrev divisor (d : Division r) := d.slot 2
abbrev flag (d : Division r) := d.slot 3
abbrev a (d : Division r) := d.slot 4
abbrev b (d : Division r) := d.slot 5
abbrev scratch (d : Division r) := d.slot 6

theorem ne (d : Division r) {i j : Fin 7} (h : i ≠ j) : d.slot i ≠ d.slot j := fun e => h (d.distinct e)

def check (d : Division r) : Code r := Macro.le d.flag d.divisor d.rem d.a d.b

def step (d : Division r) : Code r := subFrom d.rem d.divisor d.scratch ≫ₛ bumpFixed d.q ≫ₛ d.check

def loop (d : Division r) : Code r := whilePred d.flag d.step

def Ready (d : Division r) (v : Values r) : Prop := v d.flag = (decide (v d.divisor ≤ v d.rem)).toNat

def Fixed (d : Division r) (v u : Values r) : Prop := ∀ j,
  j ≠ d.q → j ≠ d.rem → j ≠ d.flag → j ≠ d.a → j ≠ d.b → j ≠ d.scratch → u j = v j

theorem check_changes (d : Division r) (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) (hw : 0 < w)
    (hf : v d.flag < 2) : ∃ u : Values r, Fits u w ∧ d.Ready u ∧
      (∀ j, j ≠ d.flag → j ≠ d.a → j ≠ d.b → u j = v j) ∧ Changes d.check input w v [] u := by
  obtain ⟨u,hu,hr,hf',he⟩ := le_changes input w v hv hw hf
    (d.ne (by decide : (2 : Fin 7) ≠ 4)) (d.ne (by decide : (1 : Fin 7) ≠ 4))
    (d.ne (by decide : (1 : Fin 7) ≠ 5)) (d.ne (by decide : (4 : Fin 7) ≠ 5))
    (d.ne (by decide : (3 : Fin 7) ≠ 4)) (d.ne (by decide : (3 : Fin 7) ≠ 5))
  refine ⟨u,hu,?_,hf',he⟩
  rw [Ready,hf' d.divisor (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide)),
    hf' d.rem (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide))]
  exact hr

theorem step_changes (d : Division r) (input : Tape) (w : ℕ) (v : Values r)
    (hv : Fits v w) (hw : 0 < w) (hf : v d.flag < 2) (hq : v d.q+1 < 2^w) :
    ∃ u : Values r, Fits u w ∧ d.Ready u ∧ d.Fixed v u ∧ u d.q = v d.q+1 ∧
      u d.rem = v d.rem-v d.divisor ∧ Changes d.step input w v [] u := by
  let a := Function.update (Function.update v d.rem (v d.rem-v d.divisor)) d.scratch 0
  let b := Function.update a d.q (a d.q+1)
  have he := subFrom_changes input w v hv (d.ne (by decide : (1 : Fin 7) ≠ 6))
    (d.ne (by decide : (2 : Fin 7) ≠ 6))
  have ha : Fits a w := updates_fit (updates_fit hv d.rem _ ((Nat.sub_le ..).trans_lt (hv d.rem))) d.scratch 0 (Nat.two_pow_pos w)
  have qa : a d.q = v d.q := by simp [a,d.ne (by decide : (0 : Fin 7) ≠ 1),d.ne (by decide : (0 : Fin 7) ≠ 6)]
  have qfit : a d.q+1 < 2^w := qa ▸ hq
  have hb : Fits b w := updates_fit ha d.q _ qfit
  have hfb : b d.flag < 2 := by
    simpa [b,a,d.ne (by decide : (3 : Fin 7) ≠ 0),d.ne (by decide : (3 : Fin 7) ≠ 1),
      d.ne (by decide : (3 : Fin 7) ≠ 6)] using hf
  obtain ⟨u,hu,hr,hKeep,hc⟩ := d.check_changes input w b hb hw hfb
  refine ⟨u,hu,hr,?_,?_,?_,he.seq ((inc_changes input w a ha d.q qfit).seq hc)⟩
  · intro j h₀ h₁ h₃ h₄ h₅ h₆
    rw [hKeep _ h₃ h₄ h₅]
    simp [b,a,h₀,h₁,h₆]
  · rw [hKeep d.q (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide))]
    simp [b,qa]
  · rw [hKeep d.rem (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide))]
    simp [b,a,d.ne (by decide : (1 : Fin 7) ≠ 0),d.ne (by decide : (1 : Fin 7) ≠ 6)]

private theorem divStep (a b : ℕ) (hb : 0 < b) (h : b ≤ a) :
    (a-b)/b+1 = a/b ∧ (a-b)%b = a%b := by
  have he : a-b+b = a := Nat.sub_add_cancel h
  exact ⟨(Nat.add_div_right (a-b) hb).symm.trans (congrArg (· / b) he),
    (Nat.add_mod_right (a-b) b).symm.trans (congrArg (· % b) he)⟩

theorem loop_changes (d : Division r) (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) (hw : 0 < w)
    (hready : d.Ready v) (hd : 0 < v d.divisor) (hQ : v d.q + v d.rem / v d.divisor < 2^w) :
    ∃ u : Values r, Fits u w ∧ d.Fixed v u ∧ u d.q = v d.q + v d.rem / v d.divisor ∧
      u d.rem = v d.rem % v d.divisor ∧ u d.flag = 0 ∧ Changes d.loop input w v [] u := by
  generalize he : v d.rem = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases h : v d.divisor ≤ v d.rem
    · have hflag : v d.flag = true.toNat := by simpa [Ready,h] using hready
      have hf : v d.flag < 2 := by simp [hflag]
      have hq : v d.q+1 < 2^w := by have := Nat.div_pos h hd; omega
      obtain ⟨u,hu,hRu,hKeep,hQ',hR',hE⟩ := d.step_changes input w v hv hw hf hq
      have hDiv : u d.divisor = v d.divisor := hKeep d.divisor
        (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide))
      obtain ⟨hQu,hRe⟩ := divStep (v d.rem) (v d.divisor) hd h
      have hPu : u d.q+u d.rem/u d.divisor = v d.q+v d.rem/v d.divisor := by
        rw [hQ',hR',hDiv,← hQu]
        omega
      have hu' : u d.rem < n := by omega
      obtain ⟨z,hz,hK,hzQ,hzR,hzF,hzE⟩ := ih (u d.rem) hu' u hu hRu (by rwa [hDiv]) (hPu ▸ hQ) rfl
      refine ⟨z,hz,?_,?_,?_,hzF,?_⟩
      · intro j h₀ h₁ h₃ h₄ h₅ h₆
        exact (hK j h₀ h₁ h₃ h₄ h₅ h₆).trans (hKeep j h₀ h₁ h₃ h₄ h₅ h₆)
      · rw [hzQ,hPu,he]
      · rw [hzR,hR',hDiv,hRe,he]
      · exact Eval.again (flag_bit input w v d.flag true hw hflag) hE hzE
    · have hflag : v d.flag = false.toNat := by simpa [Ready,h] using hready
      refine ⟨v,hv,fun _ _ _ _ _ _ _ => rfl,?_,?_,hflag,Eval.stop (flag_bit input w v d.flag false hw hflag)⟩
      · rw [Nat.div_eq_of_lt (by omega),Nat.add_zero]
      · rw [Nat.mod_eq_of_lt (by omega : n < v d.divisor),he]

end Division
end Grid.Closed.Register
