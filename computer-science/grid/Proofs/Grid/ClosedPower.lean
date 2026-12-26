import Grid.ClosedQuotient

/-! Powers are evaluated by a bounded binary-counter loop whose body is
closed multiplication. The exponent and base are copied once. -/
namespace Grid.Closed.Register
open Code Macro CircuitTape

structure Exponent (r : ℕ) where
  slot : Fin 6 → Fin r
  distinct : Function.Injective slot

namespace Exponent

abbrev dst (d : Exponent r) := d.slot 0
abbrev base (d : Exponent r) := d.slot 1
abbrev exp (d : Exponent r) := d.slot 2
abbrev copy (d : Exponent r) := d.slot 3
abbrev count (d : Exponent r) := d.slot 4
abbrev scratch (d : Exponent r) := d.slot 5

theorem ne (d : Exponent r) {i j : Fin 6} (h : i ≠ j) : d.slot i ≠ d.slot j := fun e => h (d.distinct e)

def step (d : Exponent r) : Code r := times d.dst d.dst d.base d.copy d.count d.scratch ≫ₛ decrement d.exp

def loop (d : Exponent r) : Code r := repeatPositive d.exp d.step

def Fixed (d : Exponent r) (v u : Values r) : Prop := ∀ j,
  j ≠ d.dst → j ≠ d.exp → j ≠ d.copy → j ≠ d.count → j ≠ d.scratch → u j = v j

theorem step_changes (d : Exponent r) (input : Tape) (w : ℕ) (v : Values r)
    (hv : Fits v w) (hf : v d.dst*v d.base < 2^w) :
    ∃ u : Values r, Fits u w ∧ d.Fixed v u ∧ u d.dst = v d.dst*v d.base ∧
      u d.exp = v d.exp-1 ∧ Changes d.step input w v [] u := by
  obtain ⟨a,ha,hA,hK,hE⟩ := times_changes input w v hv
    (d.ne (by decide : (0 : Fin 6) ≠ 3)) (d.ne (by decide : (0 : Fin 6) ≠ 4)) (d.ne (by decide : (0 : Fin 6) ≠ 5))
    (d.ne (by decide : (3 : Fin 6) ≠ 4)) (d.ne (by decide : (3 : Fin 6) ≠ 5)) (d.ne (by decide : (4 : Fin 6) ≠ 5))
    (d.ne (by decide : (0 : Fin 6) ≠ 3)) (d.ne (by decide : (1 : Fin 6) ≠ 4)) (d.ne (by decide : (1 : Fin 6) ≠ 3)) hf
  let u := Function.update a d.exp (a d.exp-1)
  have he := hK d.exp (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide))
  refine ⟨u,updates_fit ha d.exp _ ((Nat.sub_le ..).trans_lt (ha d.exp)),?_,?_,?_,hE.seq (dec_changes input w a ha d.exp)⟩
  · intro j h₀ h₂ h₃ h₄ h₅
    simpa [u,h₂] using hK j h₀ h₃ h₄ h₅
  · simpa [u,d.ne (by decide : (0 : Fin 6) ≠ 2)] using hA
  · simp [u,he]

theorem iterate (d : Exponent r) (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w)
    (hf : v d.dst * v d.base ^ v d.exp < 2^w) :
    ∃ u : Values r, Fits u w ∧ d.Fixed v u ∧ u d.dst = v d.dst * v d.base ^ v d.exp ∧
      u d.exp = 0 ∧ Iterations d.exp d.step (bank input w v) [] (bank input w u) := by
  generalize he : v d.exp = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hz : n = 0
    · refine ⟨v,hv,fun _ _ _ _ _ _ => rfl,?_,he.trans hz,.stop (bank_AtWord ..) ?_⟩
      · rw [hz,pow_zero,mul_one]
      · rw [digits_value _ _ (hv d.exp),he,hz]
    · have hp : 0 < v d.exp := by omega
      have hm : v d.dst*v d.base < 2^w := by
        by_cases h : v d.base = 0
        · simp [h,Nat.two_pow_pos]
        · have hb := Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) hp
          rw [pow_one] at hb
          exact (Nat.mul_le_mul_left _ hb).trans_lt hf
      obtain ⟨a,ha,hK,hA,hE,hStep⟩ := d.step_changes input w v hv hm
      have hb : a d.base = v d.base := hK d.base
        (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide))
      have hn : a d.exp < n := by omega
      have hnext : (v d.exp-1)+1 = v d.exp := by omega
      have hmul : a d.dst * a d.base ^ a d.exp = v d.dst * v d.base ^ v d.exp := by
        rw [hA,hb,hE]
        conv_rhs => rw [← hnext,Nat.pow_succ]
        rw [Nat.mul_assoc,Nat.mul_comm (v d.base)]
      obtain ⟨u,hu,hKu,huv,huE,hLoop⟩ := ih (a d.exp) hn a ha (hmul ▸ hf) rfl
      refine ⟨u,hu,?_,huv.trans (hmul.trans (by rw [he])),huE,?_⟩
      · intro j h₀ h₂ h₃ h₄ h₅
        exact (hKu j h₀ h₂ h₃ h₄ h₅).trans (hK j h₀ h₂ h₃ h₄ h₅)
      · have hv' : 0 < littleValue (digits w (v d.exp)) := by rwa [digits_value _ _ (hv d.exp)]
        exact .step (bank_AtWord ..) hv' hStep hLoop

theorem exponent_changes (d : Exponent r) (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) (hw : 0 < w)
    {base exp : Fin r} (hb : base ≠ d.base) (he : exp ≠ d.exp) (he' : exp ≠ d.base)
    (hf : v base ^ v exp < 2^w) :
    ∃ u : Values r, Fits u w ∧ u d.dst = v base ^ v exp ∧
      (∀ j, (∀ k, j ≠ d.slot k) → u j = v j) ∧
      Changes (Macro.exponent d.dst base exp d.base d.exp d.copy d.count d.scratch) input w v [] u := by
  let a := Function.update v d.base (v base)
  let b := Function.update a d.exp (a exp)
  let c := Function.update b d.dst 1
  have ha := updates_fit hv d.base _ (hv base)
  have hB := updates_fit ha d.exp _ (ha exp)
  have hc := updates_fit hB d.dst 1 (below_pow w hw)
  have hC : c d.dst * c d.base ^ c d.exp = v base ^ v exp := by
    simp [c,b,a,he',d.ne (by decide : (1 : Fin 6) ≠ 0),d.ne (by decide : (1 : Fin 6) ≠ 2),
      d.ne (by decide : (2 : Fin 6) ≠ 0)]
  obtain ⟨u,hu,hK,huv,_,hLoop⟩ := d.iterate input w c hc (hC ▸ hf)
  refine ⟨u,hu,huv.trans hC,?_,?_⟩
  · intro j hj
    rw [hK j (hj 0) (hj 2) (hj 3) (hj 4) (hj 5)]
    have h₀ : j ≠ d.dst := hj 0
    have h₁ : j ≠ d.base := hj 1
    have h₂ : j ≠ d.exp := hj 2
    simp [c,b,a,h₀,h₁,h₂]
  · exact (copy_changes input w v hb).seq ((copy_changes input w a he).seq
      ((install_changes input w b d.dst 1 (below_pow w hw)).seq hLoop.eval))

end Exponent
end Grid.Closed.Register
