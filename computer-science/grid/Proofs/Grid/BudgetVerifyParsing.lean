import Grid.BudgetVerifyRaw
import Grid.ScanDigitsSpace

/-! Charges for actual delimiter and side-field scans. A malformed field
charges the attempted reads, with no successful parse assumption. -/
namespace Grid.BudgetVerify
open Pipeline (little splitOutput)

def splitMeter : List Bool → Option (List Bool × List Bool) × ℕ
  | true::true::rest => (some ([],rest),2)
  | false::b::rest =>
    let r := splitMeter rest
    (r.1.map (fun p => (b::p.1,p.2)),r.2+3)
  | _ => (none,2)

theorem splitMeter_value (bits : List Bool) : (splitMeter bits).1 = splitOutput bits := by
  cases bits with
  | nil => rfl
  | cons a bits =>
    cases bits with
    | nil => cases a <;> rfl
    | cons b bits =>
      cases a with
      | false => simp only [splitMeter,splitOutput,splitMeter_value bits]
      | true => cases b <;> rfl
termination_by bits.length

theorem splitMeter_cost (bits : List Bool) : (splitMeter bits).2 ≤ 2*(bits.length+1) := by
  cases bits with
  | nil => exact le_rfl
  | cons a bits =>
    cases bits with
    | nil => cases a <;> decide
    | cons b bits =>
      cases a with
      | false =>
        have h := splitMeter_cost bits
        simp only [splitMeter,List.length_cons]
        omega
      | true => cases b <;> simp [splitMeter]
termination_by bits.length

private theorem splitMeter_digits {bits digits tail : List Bool}
    (h : (splitMeter bits).1 = some (digits,tail)) : digits.length ≤ bits.length := by
  cases bits with
  | nil => simp [splitMeter] at h
  | cons a bits =>
    cases bits with
    | nil => cases a <;> simp [splitMeter] at h
    | cons b bits =>
      cases a with
      | true =>
        cases b <;> simp [splitMeter] at h
        obtain ⟨rfl,rfl⟩ := h
        simp
      | false =>
        cases hp : (splitMeter bits).1 with
        | none => simp [splitMeter,hp] at h
        | some p =>
          obtain ⟨ds,t⟩ := p
          simp only [splitMeter,hp] at h
          change some (b::ds,t) = some (digits,tail) at h
          injection h with h
          cases h
          exact (Nat.succ_le_succ (splitMeter_digits hp)).trans (Nat.le_succ _)
termination_by bits.length

def wordMeter (bits : List Bool) : Option (List Bool × List Bool) × ℕ :=
  let r := splitMeter bits
  match r.1 with
  | none => (none,r.2+1)
  | some (digits,tail) =>
    (if digits = checkedDigits (little digits) then some (digits,tail) else none,
      r.2+8*(digits.length+1))

theorem wordMeter_value (bits : List Bool) : (wordMeter bits).1 = readWord bits := by
  simp only [wordMeter,readWord,splitMeter_value]
  cases splitOutput bits with
  | none => rfl
  | some p => cases p; rfl

theorem wordMeter_cost (bits : List Bool) : (wordMeter bits).2 ≤ 10*(bits.length+1) := by
  have hh := splitMeter_cost bits
  simp only [wordMeter]
  split
  · omega
  · rename_i d t h
    have := splitMeter_digits h
    omega

def sidesMeter : ℕ → List Bool → Option (List ℕ × List Bool) × ℕ
  | 0, bits => (some ([],bits),1)
  | d+1, bits =>
    let a := wordMeter bits
    match a.1 with
    | none => (none,a.2+1)
    | some (digits,tail) =>
      let r := sidesMeter d tail
      ((r.1.map fun p => (little digits::p.1,p.2)),a.2+r.2+3*(digits.length+1)+1)

theorem sidesMeter_value (d : ℕ) (bits : List Bool) :
    (sidesMeter d bits).1 = readSides d bits := by
  induction d generalizing bits with
  | zero => rfl
  | succ d ih =>
    simp only [sidesMeter,readSides,wordMeter_value]
    cases he : readWord bits with
    | none => rfl
    | some p =>
      obtain ⟨a,t⟩ := p
      simp only [ih]
      change (readSides d t).map (fun p => (little a::p.1,p.2)) =
        (readSides d t).bind (fun p => some (little a::p.1,p.2))
      cases readSides d t <;> rfl

theorem sidesMeter_cost (d : ℕ) (bits : List Bool) :
    (sidesMeter d bits).2 ≤ 16*d*(bits.length+1)+1 := by
  induction d generalizing bits with
  | zero => simp [sidesMeter]
  | succ d ih =>
    have ha := wordMeter_cost bits
    simp only [sidesMeter]
    split
    · rw [Nat.mul_succ 16,Nat.add_mul]
      exact (Nat.add_le_add_right ha 1).trans (by
        have hs := Nat.zero_le ((16*d)*(bits.length+1)); omega)
    · rename_i ds tail h
      rw [wordMeter_value] at h
      have hh := readWord_consumes h
      have hi := (ih tail).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left (16*d) (by omega : tail.length+1 ≤ bits.length+1)) 1)
      rw [Nat.mul_succ 16,Nat.add_mul]
      dsimp only
      omega

theorem product_word_bound {d : ℕ} {bits : List Bool} {s : List ℕ} {rest : List Bool}
    (h : readSides d bits = some (s,rest)) : s.prod.size ≤ bits.length+1 := by
  induction d generalizing bits s rest with
  | zero =>
    simp [readSides] at h
    obtain ⟨rfl,rfl⟩ := h
    have he : ([ ] : List ℕ).prod.size = 1 := by decide
    omega
  | succ d ih =>
    unfold readSides at h
    obtain ⟨⟨digits,tail⟩,hd,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨as,rs⟩,ha,h⟩ := Option.bind_eq_some.mp h
    change some (little digits :: as,rs) = some (s,rest) at h
    injection h with h
    cases h
    have hh := ih ha
    have hp := readWord_consumes hd
    rw [List.prod_cons]
    apply (ScanDigits.size_product _ _).trans
    have hl := numeral_bits digits
    omega

end Grid.BudgetVerify
