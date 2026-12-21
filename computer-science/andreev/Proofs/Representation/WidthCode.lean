import FieldArithmetic
import SymbolNumber
import OrbitWord
import WidthBits
import GuardTime
import FilterTime
import Mathlib.Data.Nat.Bitwise

namespace Andreev.Bit

/-- A fixed-width binary encoding distinguishes the naturals that fit in that width. -/
theorem widthBits_inj {a b l : ℕ} (ha : a < 2 ^ l) (hb : b < 2 ^ l)
    (he : widthBits a l = widthBits b l) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < l
  · have digits : (fun k : Fin l => digitBit a k.val) =
        (fun k : Fin l => digitBit b k.val) :=
      List.ofFn_injective he
    simpa only [Nat.testBit_to_div_mod, digitBit] using congrFun digits ⟨j, hj⟩
  · have hpow : 2 ^ l ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj)
    rw [Nat.testBit_eq_false_of_lt (ha.trans_le hpow),
      Nat.testBit_eq_false_of_lt (hb.trans_le hpow)]

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}

/-- The capped divisor gives the original quotient even when the power exceeds the dividend. -/
private theorem div_min_succ (a d : ℕ) : a / min (a + 1) d = a / d := by
  by_cases h : d ≤ a + 1
  · rw [min_eq_right h]
  · rw [min_eq_left (Nat.le_of_not_ge h), Nat.div_eq_of_lt (Nat.lt_succ_self _),
      Nat.div_eq_of_lt (by omega : a < d)]

/-- Compute the little-endian digits in the requested unary width. -/
theorem WordTime.widthCode {a l : I → ℕ}
    (ha : WordTime x (fun i => marks (a i))) (hl : WordTime x (fun i => marks (l i))) :
    WordTime x (fun i => widthBits (a i) (l i)) := by
  let env := fun k : (i : I) × Fin (l i) => x k.1
  let pos := fun k : (i : I) × Fin (l i) => marks k.2.val
  let input := fun k => wordPair (env k) (pos k)
  have idx := WordTime.snd env pos
  have dividend := (WordTime.fst env pos).trans (ha.reindex Sigma.fst)
  have two := WordTime.fixed input (marks 2)
  have power := two.cappedPow idx dividend
  have remainder := (dividend.div power).mod two
  have test := (WordTime.fixed input (marks 1)).le remainder
  have elem : WordTime input (fun k => [digitBit (a k.1) k.2.val]) := by
    refine test.congr (fun _ => rfl) ?_
    intro k
    simp only [digitBit, div_min_succ]
    have h : 1 ≤ a k.1 / 2 ^ k.2.val % 2 ↔ a k.1 / 2 ^ k.2.val % 2 = 1 := by omega
    apply congrArg (fun b : Bool => [b])
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using h)
  refine (WordTime.rangeBind (fun i j => [digitBit (a i) j.val]) hl elem).congr
    (fun _ => rfl) ?_
  intro i
  rw [widthBits, List.ofFn_eq_map, List.map_eq_bind]

/-- Encode each input bit by the corresponding fixed block. -/
theorem WordTime.encodeWord {w : I → List Bool} (hw : WordTime x w) :
    WordTime x (fun i => Andreev.Word.encode (w i)) := by
  let block (b : Bool) := (if b then [false] else []) ++ [false, true, true]
  refine (hw.trans (WordTime.bind w block)).congr (fun _ => rfl) ?_
  intro i
  induction w i with
  | nil => rfl
  | cons b tail ih => simp only [List.cons_bind, Andreev.Word.encode, block, ih]

#print axioms widthBits_inj
#print axioms WordTime.widthCode
#print axioms WordTime.encodeWord

end Andreev.Bit
