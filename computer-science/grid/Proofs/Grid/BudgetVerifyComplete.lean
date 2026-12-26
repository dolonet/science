import Grid.BudgetVerifyParsing
import Grid.BudgetVerifyPipeline

/-! Composition of the delimiter, side, and evidence scanners with the
actual verifier. The parse meter reserves polynomial word operations for
bounded binary numerals, lengths, and the final dimension checks. -/
namespace Grid.BudgetVerify
open Pipeline (little)

def shapeCharge (bits : List Bool) := 16*(bits.length+1)^2

def rectMeter (bits : List Bool) : Option Box × ℕ :=
  let a := wordMeter bits
  match a.1 with
  | none => (none,a.2+shapeCharge bits)
  | some (digits,tail) =>
    let d := little digits
    if d ≤ tail.length then
      let s := sidesMeter d tail
      match s.1 with
      | none => (none,a.2+s.2+shapeCharge bits)
      | some (sides,tail) =>
        let b := wordMeter tail
        (b.1.bind (fun p => checkBox sides p.1 p.2),a.2+s.2+b.2+shapeCharge bits)
    else (none,a.2+shapeCharge bits)

def rowMeter (bits : List Bool) : Option Box × ℕ :=
  let a := wordMeter bits
  (a.1.bind (fun p => checkBox [binaryWidth p.2.length-1] p.1 p.2),a.2+shapeCharge bits)

theorem rectMeter_value (bits : List Bool) : (rectMeter bits).1 = readRect bits := by
  simp only [rectMeter,readRect,wordMeter_value]
  cases ha : readWord bits with
  | none => rfl
  | some p =>
    obtain ⟨ds,t⟩ := p
    by_cases hd : little ds ≤ t.length
    · simp [hd, sidesMeter_value, Option.bind]
      cases hs : readSides (little ds) t with
      | none => rfl
      | some p => obtain ⟨s,u⟩ := p; cases readWord u <;> rfl
    · simp [hd, Option.bind]

theorem rowMeter_value (bits : List Bool) : (rowMeter bits).1 = readRow bits := by
  simp only [rowMeter,readRow,wordMeter_value]
  rfl

private theorem shape_base (t : ℕ) (h : 0 < t) : t ≤ t^2 := by
  rw [pow_two]
  exact Nat.le_mul_of_pos_right _ h

theorem rectMeter_cost (bits : List Bool) :
    (rectMeter bits).2 ≤ 56*(bits.length+1)^2 := by
  let L := bits.length+1
  let S := L^2
  have hL : L ≤ S := shape_base L (Nat.succ_pos _)
  have ha := (wordMeter_cost bits).trans (Nat.mul_le_mul_left 10 hL)
  have hf : shapeCharge bits = 16*S := rfl
  simp only [rectMeter]
  split
  · rw [hf]
    change (wordMeter bits).2+16*S ≤ 56*S
    omega
  · rename_i ds t hd
    have hh := readWord_consumes ((wordMeter_value bits) ▸ hd)
    split
    · rename_i hj
      have hT : t.length+1 ≤ L := by dsimp only [L]; omega
      have hJ : little ds ≤ L := hj.trans (by omega)
      have hd' : (sidesMeter (little ds) t).2 ≤ 16*S+1 := by
        apply (sidesMeter_cost _ _).trans
        rw [show 16*S = (16*L)*L by simp only [S,pow_two,Nat.mul_assoc]]
        exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hJ) hT) 1
      split
      · change (wordMeter bits).2+(sidesMeter (little ds) t).2+shapeCharge bits ≤ _
        rw [hf]
        change _ ≤ 56*S
        have hS : 1 ≤ S := (Nat.succ_le_succ (Nat.zero_le _)).trans hL
        omega
      · rename_i s tail hs
        have hs' := (sides_length ((sidesMeter_value (little ds) t) ▸ hs)).2
        have htail : tail.length+1 ≤ L := by omega
        have hb := (wordMeter_cost tail).trans (Nat.mul_le_mul_left 10 (htail.trans hL))
        change (wordMeter bits).2+(sidesMeter (little ds) t).2+
          (wordMeter tail).2+shapeCharge bits ≤ _
        rw [hf]
        change _ ≤ 56*S
        omega
    · change (wordMeter bits).2+shapeCharge bits ≤ _
      rw [hf]
      change _ ≤ 56*S
      omega

theorem rowMeter_cost (bits : List Bool) :
    (rowMeter bits).2 ≤ 56*(bits.length+1)^2 := by
  have ha := (wordMeter_cost bits).trans
    (Nat.mul_le_mul_left 10 (shape_base (bits.length+1) (Nat.succ_pos _)))
  change (wordMeter bits).2 + 16*(bits.length+1)^2 ≤ _
  omega

def measured (p : Option Box × ℕ) (full : Bool) (bits : List Bool) : Bool × ℕ :=
  let r := verifyParsed p.1 full bits
  (r.1,p.2+8*(bits.length+1)+r.2)

def runRect (full : Bool) (bits cert : List Bool) := measured (rectMeter bits) full cert

def runRow (full : Bool) (bits cert : List Bool) := measured (rowMeter bits) full cert

theorem runRect_value (full : Bool) (bits cert : List Bool) :
    (runRect full bits cert).1 = (verifyRect full bits cert).1 := by
  simp only [runRect,measured,verifyRect,rectMeter_value]

theorem runRow_value (full : Bool) (bits cert : List Bool) :
    (runRow full bits cert).1 = (verifyRow full bits cert).1 := by
  simp only [runRow,measured,verifyRow,rowMeter_value]

private theorem extra_bound (M L : ℕ) :
    56*(M+1)^2+8*(L+1) ≤ parseCharge M L := by
  let U := M+L+1
  have hm : M+1 ≤ U := by dsimp [U]; omega
  have hl : L+1 ≤ U := by dsimp [U]; omega
  have h₁ : U ≤ U^3 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos (M+L)) (show 1 ≤ 3 by decide)
  have h₂ : U^2 ≤ U^3 := Nat.pow_le_pow_right (Nat.succ_pos (M+L)) (by decide)
  exact (Nat.add_le_add (Nat.mul_le_mul_left 56 ((Nat.pow_le_pow_left hm 2).trans h₂))
    (Nat.mul_le_mul_left 8 (hl.trans h₁))).trans (by unfold parseCharge; change _ ≤ 64*U^3; omega)

theorem runRect_time (full : Bool) (bits cert : List Bool) :
    (runRect full bits cert).2 ≤ totalCharge bits.length cert.length := by
  have h := verifyRect_time full bits cert
  have hp := rectMeter_cost bits
  have hh := extra_bound bits.length cert.length
  simp only [verifyRect,totalCharge] at h
  simp only [runRect,measured,rectMeter_value,totalCharge]
  omega

theorem runRow_time (full : Bool) (bits cert : List Bool) :
    (runRow full bits cert).2 ≤ totalCharge bits.length cert.length := by
  have h := verifyRow_time full bits cert
  have hp := rowMeter_cost bits
  have hh := extra_bound bits.length cert.length
  simp only [verifyRow,totalCharge] at h
  simp only [runRow,measured,rowMeter_value,totalCharge]
  omega

theorem runRect_exact (full : Bool) (bits : List Bool) :
    (∃ x, readRect bits = some x ∧ x.yes full) ↔
      ∃ cert, cert.length ≤ cap bits.length ∧ (runRect full bits cert).1 = true := by
  simpa only [runRect_value] using verifyRect_exact full bits

theorem runRow_exact (full : Bool) (bits : List Bool) :
    (∃ x, readRow bits = some x ∧ x.yes full) ↔
      ∃ cert, cert.length ≤ cap bits.length ∧ (runRow full bits cert).1 = true := by
  simpa only [runRow_value] using verifyRow_exact full bits

theorem runRect_reject (full : Bool) (bits cert : List Bool) (h : readRect bits = none) :
    (runRect full bits cert).1 = false := by
  rw [runRect_value]
  exact verifyRect_reject full bits cert h

theorem runRow_reject (full : Bool) (bits cert : List Bool) (h : readRow bits = none) :
    (runRow full bits cert).1 = false := by
  rw [runRow_value]
  exact verifyRow_reject full bits cert h

theorem pipeline_runRow (P : Complexity.CookTableau.ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) (full : Bool) :
    (∃ s ≤ T, P.toMachine.acceptsAt (Complexity.CookTableau.inputSymbols zero one input) s) ↔
      ∃ out cert, (Pipeline.scanPipeline P zero one input T).value = some out ∧
        cert.length ≤ cap out.length ∧ (runRow full out cert).1 = true := by
  simpa only [runRow_value] using pipeline_verified P zero one input T full

end Grid.BudgetVerify
