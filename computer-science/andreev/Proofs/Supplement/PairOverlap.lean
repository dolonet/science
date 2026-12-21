import Concrete
import Switch
import Field27

/-! The three-row example with an overlapping switch menu over the field of order 27. -/

open Andreev.Projection DG285

namespace Andreev.PairLists

abbrev OverlapLine := BoundedPolynomial K27 1

/-- The allowed columns of row 2 for the indicated program. -/
def overlapMenu (program : Bool) (col : K27) : Prop :=
  col = 0 ∨ col = if program then 2 else 1

private def bitColumn (col : K27) : Prop := col = 0 ∨ col = 1

/-- Rows 0 and 1 have bit columns. Row 2 uses the selected menu. -/
def overlapFits (program : Bool) (line : OverlapLine) : Prop :=
  bitColumn (line.val.eval 0) ∧ bitColumn (line.val.eval 1) ∧
    overlapMenu program (line.val.eval 2)

noncomputable def overlapZero : OverlapLine :=
  ⟨0, by simp⟩

private theorem two_ne_zero : (2 : K27) ≠ 0 := by decide
private theorem two_ne_one : (2 : K27) ≠ 1 := by decide

private theorem neg_one : -(1 : K27) = 2 := by
  calc
    -(1 : K27) = 2 - 3 := by ring
    _ = 2 := by rw [K27.three, sub_zero]

private theorem two_sub_one : (2 : K27) - 1 = 1 := by ring

private noncomputable def lineAt (values : K27 × K27) : OverlapLine :=
  Switch.affineEquiv.symm values

private theorem lineAt_values (values : K27 × K27) :
    ((lineAt values).val.eval 0, (lineAt values).val.eval 1) = values :=
  Switch.affineEquiv.apply_symm_apply values

private theorem lineAt_eval_two (values : K27 × K27) :
    (lineAt values).val.eval 2 = -values.1 - values.2 := by
  change (Polynomial.C values.1 + Polynomial.monomial 1 (values.2 - values.1)).eval 2 =
    -values.1 - values.2
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_monomial, pow_one]
  calc
    _ = -values.1 - values.2 + 3 * values.2 := by ring
    _ = _ := by rw [K27.three, zero_mul, add_zero]

private def bit (b : Bool) : K27 := if b then 1 else 0

private theorem bit_injective : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp [bit] at h ⊢

private noncomputable def wordLine (word : Bool × Bool) : OverlapLine :=
  lineAt (bit word.1, bit word.2)

private theorem wordLine_injective : Function.Injective wordLine := by
  intro a b h
  have he := congrArg (Switch.affineEquiv (E := K27)) h
  change Switch.affineEquiv (lineAt _) = Switch.affineEquiv (lineAt _) at he
  simp only [lineAt, Equiv.apply_symm_apply] at he
  exact Prod.ext (bit_injective (congrArg Prod.fst he))
    (bit_injective (congrArg Prod.snd he))

private theorem exists_wordLine (line : OverlapLine)
    (h0 : bitColumn (line.val.eval 0)) (h1 : bitColumn (line.val.eval 1)) :
    ∃ word, wordLine word = line := by
  have column (v : K27) (hv : bitColumn v) : ∃ b, bit b = v := by
    rcases hv with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  obtain ⟨a, ha⟩ := column _ h0
  obtain ⟨b, hb⟩ := column _ h1
  refine ⟨(a, b), Switch.affineEquiv.injective ?_⟩
  change ((lineAt (bit a, bit b)).val.eval 0, (lineAt (bit a, bit b)).val.eval 1) =
    (line.val.eval 0, line.val.eval 1)
  rw [lineAt_values, ha, hb]

private def wordFits (program : Bool) (word : Bool × Bool) : Bool :=
  (!word.1 && !word.2) || (program == Bool.xor word.1 word.2)

private theorem wordLine_fits (program : Bool) (word : Bool × Bool) :
    overlapFits program (wordLine word) ↔ wordFits program word = true := by
  rcases word with ⟨a, b⟩
  have h := lineAt_values (bit a, bit b)
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  change (lineAt (bit a, bit b)).val.eval 0 = bit a at h0
  change (lineAt (bit a, bit b)).val.eval 1 = bit b at h1
  unfold overlapFits wordLine
  rw [h0, h1, lineAt_eval_two]
  cases program <;> cases a <;> cases b <;>
    simp [bit, bitColumn, overlapMenu, wordFits, Bool.xor, neg_one, two_sub_one,
      two_ne_one, Ne.symm two_ne_one, two_ne_zero]

private theorem wordLine_has_program (word : Bool × Bool) :
    overlapFits (Bool.xor word.1 word.2) (wordLine word) := by
  rw [wordLine_fits]
  simp [wordFits]

/-- Exactly five pairs of a program and a fitting line are accepted. -/
theorem overlap_pair_count :
    Nat.card {q : Bool × OverlapLine // overlapFits q.1 q.2} = 5 := by
  let encode : {q : Bool × (Bool × Bool) // wordFits q.1 q.2 = true} →
      {q : Bool × OverlapLine // overlapFits q.1 q.2} :=
    fun q => ⟨(q.val.1, wordLine q.val.2), (wordLine_fits _ _).mpr q.property⟩
  have he : Function.Bijective encode := by
    constructor
    · intro a b h
      have hh := congrArg Subtype.val h
      apply Subtype.ext
      have hprogram := congrArg Prod.fst hh
      have hline := congrArg Prod.snd hh
      exact Prod.ext hprogram (wordLine_injective hline)
    · rintro ⟨⟨program, line⟩, h⟩
      obtain ⟨word, rfl⟩ := exists_wordLine line h.1 h.2.1
      exact ⟨⟨(program, word), (wordLine_fits _ _).mp h⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective encode he), Nat.card_eq_fintype_card]
  decide

/-- The union of the two programs' fitting lines has cardinality four. -/
theorem overlap_line_count :
    Nat.card {line : OverlapLine // ∃ program, overlapFits program line} = 4 := by
  let encode : (Bool × Bool) → {line : OverlapLine // ∃ program, overlapFits program line} :=
    fun word => ⟨wordLine word, ⟨_, wordLine_has_program word⟩⟩
  have he : Function.Bijective encode := by
    constructor
    · intro a b h
      exact wordLine_injective (congrArg Subtype.val h)
    · rintro ⟨line, program, h⟩
      obtain ⟨word, rfl⟩ := exists_wordLine line h.1 h.2.1
      exact ⟨word, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective encode he), Nat.card_eq_fintype_card]
  decide

/-- The two programs share exactly the zero line. -/
theorem overlap_both_iff_zero (line : OverlapLine) :
    overlapFits false line ∧ overlapFits true line ↔ line = overlapZero := by
  constructor
  · rintro ⟨hfalse, htrue⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := exists_wordLine line hfalse.1 hfalse.2.1
    rw [wordLine_fits] at hfalse htrue
    cases a <;> cases b <;> simp [wordFits, Bool.xor] at hfalse htrue
    apply Switch.affineEquiv.injective
    change ((lineAt (bit false, bit false)).val.eval 0,
      (lineAt (bit false, bit false)).val.eval 1) =
      (overlapZero.val.eval 0, overlapZero.val.eval 1)
    rw [lineAt_values]
    simp [bit, overlapZero]
  · rintro rfl
    simp [overlapFits, overlapMenu, bitColumn, overlapZero]

#print axioms Andreev.PairLists.overlap_pair_count
#print axioms Andreev.PairLists.overlap_line_count
#print axioms Andreev.PairLists.overlap_both_iff_zero

end Andreev.PairLists
