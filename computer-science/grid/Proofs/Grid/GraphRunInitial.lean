import Grid.GraphRunDecode

/-! Initial work tape and initial graph label, computed in bounded
registers. Only a digit and the accumulating numeral are retained. -/
namespace Grid.LogGraph.Run
open Tape
variable {states alphabet : ℕ}

private def filled (d : Fin alphabet) (j : ℕ) : ℕ :=
  (tapeEquiv alphabet j (fun _ => d)).val

private theorem filled_succ (d : Fin alphabet) (j : ℕ) :
    filled d (j+1) = filled d j + alphabet^j*d.val := rfl

private theorem blank_step (d : Fin alphabet) (j a : ℕ) :
    (a*alphabet+d.val)*alphabet^j+filled d j = a*alphabet^(j+1)+filled d (j+1) := by
  rw [filled_succ,pow_succ]
  ring

def blankRun {w : ℕ} (a : Exact w alphabet) (d : Fin alphabet)
    (b : Exact w d.val) :
    (j : ℕ) → j < 2^w → (c : Word w) → c.val*alphabet^j+filled d j < 2^w →
      Exact w (c.val*alphabet^j+filled d j)
  | 0,_,c,_ => ⟨c,by simp [filled,tapeEquiv]⟩
  | j+1,hj,c,h =>
    have hp : 1 ≤ alphabet^j := Nat.one_le_pow _ _ (Nat.zero_lt_of_lt d.isLt)
    have hc : c.val*alphabet+d.val < 2^w := by
      have hh := Nat.le_mul_of_pos_right (c.val*alphabet+d.val) hp
      rw [← blank_step] at h
      exact (hh.trans (Nat.le_add_right ..)).trans_lt h
    let l := exactMul ⟨c,rfl⟩ a ((Nat.le_add_right ..).trans_lt hc)
    let t := exactAdd l b hc
    let tail := blankRun a d b j ((Nat.lt_succ_self _).trans hj) t.val (by rw [t.property,blank_step]; exact h)
    ⟨tail.val,by rw [tail.property,t.property,blank_step]⟩

private theorem first_formula (M : Machine states alphabet) (n : ℕ) :
    (firstLabel M n).val =
      M.initial.val*((n+2)*(workSize M n*alphabet^workSize M n)) +
        filled M.blank (workSize M n) + 1 := by
  rw [firstLabel_eq]
  change ((filled M.blank (workSize M n) + alphabet^workSize M n*0) +
      (workSize M n*alphabet^workSize M n)*0) +
      ((n+2)*(workSize M n*alphabet^workSize M n))*M.initial.val + 1 = _
  simp only [mul_zero,add_zero]
  rw [Nat.mul_comm ((n+2)*_),Nat.add_comm (filled ..)]

def firstWord (M : Machine states alphabet) (n : ℕ) (L : Layout M n) :
    Exact (wordBits M n) (firstLabel M n).val :=
  let w := wordBits M n
  let k := L.workSizeWord.val
  let digit := exactWord (M.blank.isLt.trans (scalar_fit M n _ (by simp)))
  let acc := blankRun L.alphabetSize M.blank digit k.val k.isLt (zero w) (by
    simp only [zero,zero_mul,zero_add]
    rw [show k.val = workSize M n from L.workSizeWord.property]
    exact (tapeEquiv alphabet (workSize M n) (fun _ => M.blank)).isLt.trans
      (scalar_fit M n _ (by simp)))
  let blank : Exact w (filled M.blank (workSize M n)) :=
    ⟨acc.val,by
      have hh := acc.property
      simp only [zero,zero_mul,zero_add] at hh
      exact hh.trans (congrArg (filled M.blank) L.workSizeWord.property)⟩
  have hf : (firstLabel M n).val < 2^w := (firstLabel M n).isLt.trans (vertex_fit M n)
  have h : M.initial.val*((n+2)*(workSize M n*alphabet^workSize M n)) +
      filled M.blank (workSize M n) + 1 < 2^w := by rwa [first_formula M n] at hf
  let state := exactWord (M.initial.isLt.trans (scalar_fit M n _ (by simp)))
  let a := exactMul state L.inputRadix ((Nat.le_add_right ..).trans_lt
    ((Nat.le_add_right ..).trans_lt h))
  let b := exactAdd a blank ((Nat.le_add_right ..).trans_lt h)
  let c := exactAdd b (exactOne (width_pos M n)) h
  ⟨c.val,c.property.trans (first_formula M n).symm⟩

end Grid.LogGraph.Run
