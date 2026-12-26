import Grid.FiniteLowerBasic

/-! Composition shares the intermediate value on a fixed track. Both
callers have private scratch intervals. The clock composes the first
call's output-size bound with the second call's running-time bound. -/
namespace Grid.FiniteLower
open FiniteProgram ApproxRun

variable {α β γ : Type} [a : Data α] [b : Data β] [c : Data γ]
variable {f : α → β} {g : β → γ}

private def room (p : Implementation f) (q : Implementation g) := p.extra+q.extra+1

private def inP (p : Implementation f) (q : Implementation g) : Fin (p.extra+2) ↪ Fin (room p q+2) :=
  sites p.extra 3 0 2 (by change 0<3; decide) (by change 2<3; decide) (by unfold room; omega) (by
    intro h; have := congrArg Fin.val h; simp at this)

private def inQ (p : Implementation f) (q : Implementation g) : Fin (q.extra+2) ↪ Fin (room p q+2) :=
  sites q.extra (3+p.extra) 2 1 (by simp; omega) (by simp; omega) (by unfold room; omega) (by
    intro h; have := congrArg Fin.val h; simp at this)

theorem sequence_clock (p : Implementation f) (q : Implementation g) (x : α) :
    p.factor*(width x+1)^p.exponent + q.factor*(width (f x)+1)^q.exponent ≤
      (p.factor+q.factor*(coefficient a+p.factor)^q.exponent) *
        (width x+1)^(max p.exponent (max 1 p.exponent*q.exponent)) := by
  let m := width x+1
  let e := max 1 p.exponent
  have H := p.outputSize x
  have H₁ : m ≤ m^e := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < m by dsimp [m]; omega)
      (le_max_left 1 p.exponent)
  have H₂ := Nat.pow_le_pow_right (show 0 < m by dsimp [m]; omega)
    (le_max_right 1 p.exponent)
  have H₃ : width (f x)+1 ≤ (coefficient a+p.factor)*m^e := by
    rw [Nat.add_mul]
    exact H.trans (Nat.add_le_add (Nat.mul_le_mul_left _ H₁) (Nat.mul_le_mul_left _ H₂))
  have H₄ := Nat.mul_le_mul_left q.factor (Nat.pow_le_pow_left H₃ q.exponent)
  rw [mul_pow,← pow_mul,← mul_assoc] at H₄
  have H₅ := Nat.pow_le_pow_right (show 0 < m by dsimp [m]; omega) (le_max_left p.exponent (e*q.exponent))
  have H₆ := Nat.pow_le_pow_right (show 0 < m by dsimp [m]; omega) (le_max_right p.exponent (e*q.exponent))
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ H₅) (H₄.trans (Nat.mul_le_mul_left _ H₆))

def Implementation.sequence (p : Implementation f) (q : Implementation g) :
    Implementation (fun x => g (f x)) where
  extra := room p q
  code := (p.code.embed (inP p q)).sequence (q.code.embed (inQ p q))
  factor := p.factor+q.factor*(coefficient a+p.factor)^q.exponent
  exponent := max p.exponent (max 1 p.exponent*q.exponent)
  runs := by
    intro x h out
    let s : Ports (room p q+2) := ⟨h,startStack (room p q) a x,out⟩
    let t : Ports (room p q+2) := ⟨h,single 2 (encode b (f x)),out⟩
    have H0 : s.stack ((inP p q) 0) = encode a x := by simp [s,inP,startStack]
    have HE (j : Fin (p.extra+2)) (hj : j ≠ 0) : s.stack ((inP p q) j) = [] := by
      have h' : (inP p q) j ≠ 0 := fun h => hj ((inP p q).injective (h.trans (by simp [inP])))
      exact Memory.write_other (fun _ => []) h' (encode a x)
    obtain ⟨u,hu,HU⟩ := p.invoke (inP p q) x s H0 HE
    have hT : (s.write ((inP p q) 0) []).write ((inP p q) 1) (encode b (f x)) = t := by
      simp [s,t,inP,Ports.write,startStack]
    rw [hT] at HU
    have H1 : t.stack ((inQ p q) 0) = encode b (f x) := by simp [t,inQ]
    have HT (j : Fin (q.extra+2)) (hj : j ≠ 0) : t.stack ((inQ p q) j) = [] := by
      have h' : (inQ p q) j ≠ 2 := fun h => hj ((inQ p q).injective (h.trans (by simp [inQ])))
      exact Memory.write_other (fun _ => []) h' (encode b (f x))
    obtain ⟨v,hv,HV⟩ := q.invoke (inQ p q) (f x) t H1 HT
    have he : (t.write ((inQ p q) 0) []).write ((inQ p q) 1) (encode c (g (f x))) =
        (⟨h,endStack (room p q) c (g (f x)),out⟩ : Ports (room p q+2)) := by
      simp [t,inQ,Ports.write,endStack]
    rw [he] at HV
    exact ⟨u+v,(Nat.add_le_add hu hv).trans (sequence_clock p q x),Block.sequence_run _ _ HU HV⟩

end Grid.FiniteLower
