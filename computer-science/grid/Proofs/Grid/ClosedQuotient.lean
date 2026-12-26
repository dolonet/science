import Grid.ClosedDivide

/-! Initialize and execute the closed quotient-and-remainder routine.
The zero-divisor case has the natural convention and needs no loop. -/
namespace Grid.Closed.Register.Division
open Code Macro

def preserved (d : Division r) (v u : Values r) : Prop := ∀ j, (∀ k, j ≠ d.slot k) → u j = v j

theorem quotient_changes (d : Division r) (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) (hw : 0 < w)
    {num den : Fin r} (hn : num ≠ d.rem) (hn' : num ≠ d.divisor) (hd : den ≠ d.divisor)
    (hf : v d.flag < 2) :
    ∃ u : Values r, Fits u w ∧ d.preserved v u ∧ u d.q = v num / v den ∧ u d.rem = v num % v den ∧ u d.flag < 2 ∧
      Changes (Macro.quotient d.q d.rem num den d.divisor d.flag d.a d.b d.scratch) input w v [] u := by
  let a := Function.update v d.divisor (v den)
  let b := Function.update a d.rem (a num)
  let c := Function.update b d.q 0
  have ha := updates_fit hv d.divisor _ (hv den)
  have hb := updates_fit ha d.rem _ (ha num)
  have hc := updates_fit hb d.q 0 (Nat.two_pow_pos w)
  have hD : c d.divisor = v den := by
    simp [c,b,a,d.ne (by decide : (2 : Fin 7) ≠ 0),d.ne (by decide : (2 : Fin 7) ≠ 1)]
  have hR : c d.rem = v num := by simp [c,b,a,hn',d.ne (by decide : (1 : Fin 7) ≠ 0)]
  have hQ : c d.q = 0 := by simp [c]
  have hF : c d.flag < 2 := by
    simpa [c,b,a,d.ne (by decide : (3 : Fin 7) ≠ 0),d.ne (by decide : (3 : Fin 7) ≠ 1),
      d.ne (by decide : (3 : Fin 7) ≠ 2)] using hf
  have hC : d.preserved v c := by
    intro j h
    have h₀ : j ≠ d.q := h 0
    have h₁ : j ≠ d.rem := h 1
    have h₂ : j ≠ d.divisor := h 2
    simp [c,b,a,h₀,h₁,h₂]
  have headed (u : Values r) (h : Changes (ifZero d.divisor .skip (d.check ≫ₛ d.loop)) input w c [] u) :
      Changes (Macro.quotient d.q d.rem num den d.divisor d.flag d.a d.b d.scratch) input w v [] u :=
    (copy_changes input w v hd).seq ((copy_changes input w a hn).seq ((erase_changes input w b d.q).seq h))
  by_cases hz : v den = 0
  · refine ⟨c,hc,hC,?_,?_,hF,headed _ ?_⟩
    · rw [hQ,hz,Nat.div_zero]
    · rw [hR,hz,Nat.mod_zero]
    · apply ifZero_changes input w c hc
      rw [hD,hz,if_pos rfl]
      exact .skip _
  · obtain ⟨m,hm,hr,hKeep,hCheck⟩ := d.check_changes input w c hc hw hF
    have hmQ : m d.q = 0 := (hKeep d.q (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide))).trans hQ
    have hmR : m d.rem = v num := (hKeep d.rem (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide))).trans hR
    have hmD : m d.divisor = v den := (hKeep d.divisor (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide))).trans hD
    have hpos : 0 < m d.divisor := by rw [hmD]; exact Nat.pos_of_ne_zero hz
    have hbound : m d.q + m d.rem/m d.divisor < 2^w := by
      rw [hmQ,hmR,hmD,Nat.zero_add]
      exact (Nat.div_le_self ..).trans_lt (hv num)
    obtain ⟨u,hu,hFixed,huQ,huR,hFlag,hLoop⟩ := d.loop_changes input w m hm hw hr hpos hbound
    refine ⟨u,hu,?_,?_,?_,by rw [hFlag]; decide,headed _ ?_⟩
    · intro j h
      rw [hFixed j (h 0) (h 1) (h 3) (h 4) (h 5) (h 6),hKeep j (h 3) (h 4) (h 5),hC j h]
    · rwa [hmQ,hmR,hmD,Nat.zero_add] at huQ
    · rwa [hmR,hmD] at huR
    · apply ifZero_changes input w c hc
      rw [hD,if_neg hz]
      exact hCheck.seq hLoop

end Grid.Closed.Register.Division
