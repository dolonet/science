import Grid.WriterRunGraphSetup

/-! Build the blank tape numeral and initial graph label in bounded words. -/
namespace Grid.WriterRun.Graph
open Grid.LogGraph Grid.LogGraph.Run Grid.LogGraph.Tape Program
variable {states alphabet : ℕ}

private def fill (d : Fin alphabet) (j : ℕ) : ℕ := (tapeEquiv alphabet j (fun _ => d)).val

private theorem fill_step (d : Fin alphabet) (j : ℕ) : fill d (j+1) = fill d j + alphabet^j*d.val := rfl

private theorem fill_shift (d : Fin alphabet) (j a : ℕ) :
    (a*alphabet+d.val)*alphabet^j+fill d j = a*alphabet^(j+1)+fill d (j+1) := by
  rw [fill_step,pow_succ]
  ring

def blankProgram {w : ℕ} (a : Exact w alphabet) (d : Fin alphabet) (digit : Exact w d.val) :
    ℕ → Word w → Program w (Word w)
  | 0,c => GraphALU.hold [c] (.done c)
  | j+1,c => do
    let count : Word w := ⟨(j+1) % 2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    let k ← GraphALU.hold [a.val,digit.val,count] (GraphALU.mul c a.val)
    let t ← GraphALU.hold [a.val,digit.val,count] (GraphALU.add k digit.val)
    blankProgram a d digit j t

theorem blankProgram_value {w : ℕ} (a : Exact w alphabet) (d : Fin alphabet) (digit : Exact w d.val)
    (j : ℕ) (c : Word w) (h : c.val*alphabet^j+fill d j < 2^w) :
    (blankProgram a d digit j c).value.val = c.val*alphabet^j+fill d j := by
  induction j generalizing c with
  | zero => simp [blankProgram,value,fill,tapeEquiv]
  | succ j ih =>
    have he := fill_shift d j c.val
    have H := h
    rw [← he] at H
    have hp : 1 ≤ alphabet^j := Nat.one_le_pow _ _ (Nat.zero_lt_of_lt d.isLt)
    have hc : c.val*alphabet+d.val < 2^w := ((Nat.le_mul_of_pos_right _ hp).trans
      (Nat.le_add_right ..)).trans_lt H
    have hm : c.val*a.val.val < 2^w := by rw [a.property]; omega
    have ha : (Grid.LogGraph.Run.mul c a.val hm).val+digit.val.val < 2^w := by
      rw [Grid.LogGraph.Run.mul_value,a.property,digit.property]; exact hc
    simp only [blankProgram,value_bind,GraphALU.hold_value,GraphALU.mul_value _ _ hm,
      GraphALU.add_value _ _ ha]
    rw [ih]
    · rw [Grid.LogGraph.Run.add_value,Grid.LogGraph.Run.mul_value,a.property,digit.property,he]
    · rw [Grid.LogGraph.Run.add_value,Grid.LogGraph.Run.mul_value,a.property,digit.property]
      exact H

theorem blankProgram_within {w : ℕ} (a : Exact w alphabet) (d : Fin alphabet) (digit : Exact w d.val)
    (j : ℕ) (c : Word w) : Within (blankProgram a d digit j c) (8*w+1) := by
  induction j generalizing c with
  | zero =>
    apply Program.widen (GraphALU.hold_within [c] _ (done_within c))
    simp
    omega
  | succ j ih =>
    apply then_within
    · apply Program.widen (GraphALU.hold_within [_,_,_] _ (GraphALU.mul_within _ _))
      simp
      omega
    · apply then_within
      · apply Program.widen (GraphALU.hold_within [_,_,_] _ (GraphALU.add_within _ _))
        simp
        omega
      · exact ih _

private theorem first_formula (M : Machine states alphabet) (n : ℕ) :
    (firstLabel M n).val =
      M.initial.val*((n+2)*(workSize M n*alphabet^workSize M n)) +
        fill M.blank (workSize M n)+1 := by
  rw [firstLabel_eq]
  change ((fill M.blank (workSize M n) + alphabet^workSize M n*0) +
      (workSize M n*alphabet^workSize M n)*0) +
      ((n+2)*(workSize M n*alphabet^workSize M n))*M.initial.val + 1 = _
  simp only [mul_zero,add_zero]
  rw [Nat.mul_comm ((n+2)*_),Nat.add_comm (fill ..)]

def firstProgram (M : Machine states alphabet) (n : ℕ) (L : Layout M n) : Program (wordBits M n) ℕ := do
  let w := wordBits M n
  let digit := exactWord (M.blank.isLt.trans (scalar_fit M n _ (by simp)))
  let blank ← GraphALU.hold [L.inputRadix.val] (blankProgram L.alphabetSize M.blank digit L.workSizeWord.val.val (zero w))
  let start : Word w := ⟨M.initial.val,M.initial.isLt.trans (scalar_fit M n _ (by simp))⟩
  let k ← GraphALU.hold [blank] (GraphALU.mul start L.inputRadix.val)
  let label ← GraphALU.add k blank
  let succ ← GraphALU.add label (one (width_pos M n))
  pure succ.val

set_option maxHeartbeats 600000 in
theorem firstProgram_value (M : Machine states alphabet) (n : ℕ) (L : Layout M n) :
    (firstProgram M n L).value = (firstWord M n L).val.val := by
  let w := wordBits M n
  let digit : Exact w M.blank.val := exactWord (M.blank.isLt.trans (scalar_fit M n _ (by simp)))
  let blank := (blankProgram L.alphabetSize M.blank digit L.workSizeWord.val.val (zero w)).value
  have hblank : blank.val = fill M.blank (workSize M n) := by
    show (blankProgram L.alphabetSize M.blank digit L.workSizeWord.val.val (zero w)).value.val = _
    rw [blankProgram_value]
    · simp only [zero,zero_mul,zero_add,L.workSizeWord.property]
    · rw [zero,zero_mul,zero_add,L.workSizeWord.property]
      exact (tapeEquiv alphabet (workSize M n) (fun _ => M.blank)).isLt.trans
        (scalar_fit M n (alphabet^workSize M n) (by simp))
  let start : Word w := ⟨M.initial.val,M.initial.isLt.trans (scalar_fit M n _ (by simp))⟩
  have hf : start.val*L.inputRadix.val.val+blank.val+1 < 2^w := by
    change M.initial.val*L.inputRadix.val.val+blank.val+1 < 2^w
    rw [hblank,L.inputRadix.property,← first_formula]
    exact (firstLabel M n).isLt.trans (vertex_fit M n)
  have hm : start.val*L.inputRadix.val.val < 2^w := by omega
  let total := Grid.LogGraph.Run.mul start L.inputRadix.val hm
  have ha : total.val+blank.val < 2^w := by
    dsimp only [total]
    rw [Grid.LogGraph.Run.mul_value]
    omega
  let label := Grid.LogGraph.Run.add total blank ha
  have hs : label.val+(one (width_pos M n)).val < 2^w := by
    change label.val+1 < 2^w
    dsimp only [label,total]
    rw [Grid.LogGraph.Run.add_value,Grid.LogGraph.Run.mul_value]
    exact hf
  simp only [firstProgram,value_bind,value_pure,GraphALU.hold_value]
  change (GraphALU.add
    (GraphALU.add (GraphALU.mul start L.inputRadix.val).value blank).value (one (width_pos M n))).value.val = _
  rw [GraphALU.mul_value _ _ hm,GraphALU.add_value _ _ ha,GraphALU.add_value _ _ hs,
    Grid.LogGraph.Run.add_value,Grid.LogGraph.Run.add_value,Grid.LogGraph.Run.mul_value,
    (firstWord M n L).property,first_formula,hblank,L.inputRadix.property]
  rfl

theorem firstProgram_within (M : Machine states alphabet) (n : ℕ) (L : Layout M n) :
    Within (firstProgram M n L) (9*wordBits M n+1) := by
  apply then_within
  · apply Program.widen (GraphALU.hold_within [_] _ (blankProgram_within _ _ _ _ _))
    simp
    omega
  · apply then_within
    · apply Program.widen (GraphALU.hold_within [_] _ (GraphALU.mul_within _ _))
      simp
      omega
    · apply then_within
      · exact Program.widen (GraphALU.add_within _ _) (by omega)
      · apply then_within
        · exact Program.widen (GraphALU.add_within _ _) (by omega)
        · exact Program.widen (done_within _) (Nat.zero_le _)

end Grid.WriterRun.Graph
