import ReverseBlock
import InverseNumber
import WordCompare

namespace Andreev.Bit

private theorem widthBits_cons (v h : ℕ) :
    widthBits v (h+1) = digitBit v 0 :: widthBits (v/2) h := by
  unfold widthBits
  rw [List.ofFn_succ]
  congr 1
  apply congrArg List.ofFn
  funext j
  simp only [digitBit, Fin.val_succ, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm 2]

private theorem widthBits_high (v h b : ℕ) (hv : v < 2 ^ h) :
    widthBits (2 ^ h * b + v) (h+1) = widthBits v h ++ [decide (b % 2 = 1)] := by
  unfold widthBits
  rw [List.ofFn_succ']
  have low (j : Fin h) : digitBit (2 ^ h * b + v) j.val = digitBit v j.val := by
    have hexp : h = j.val + (1 + (h - j.val - 1)) := by omega
    have hpow : 2 ^ h = 2 ^ j.val * (2 * 2 ^ (h - j.val - 1)) := by
      conv_lhs => rw [hexp]
      rw [pow_add, pow_add, pow_one]
    rw [digitBit, digitBit, hpow, mul_assoc, Nat.add_comm,
      Nat.add_mul_div_left (H := pow_pos (by decide : 0 < (2 : ℕ)) _),
      mul_assoc, Nat.add_mul_mod_self_left]
  have high : digitBit (2 ^ h * b + v) h = decide (b % 2 = 1) := by
    rw [digitBit, Nat.add_comm, Nat.add_mul_div_left (H := pow_pos (by decide : 0 < (2 : ℕ)) _),
      Nat.div_eq_of_lt hv, zero_add]
  rw [show (fun j : Fin h => digitBit (2 ^ h * b + v) j.castSucc.val) =
      fun j => digitBit v j.val from funext low]
  change (List.ofFn _).concat (digitBit (2 ^ h * b + v) h) = _
  rw [high, List.concat_eq_append]

private theorem widthBits_reverseBlock (h v : ℕ) :
    widthBits (reverseBlock h v) h = (widthBits v h).reverse := by
  induction h generalizing v with
  | zero => simp [widthBits]
  | succ h ih =>
      rw [reverseBlock, widthBits_high _ _ _ (reverseBlock_lt h (v/2)),
        widthBits_cons, List.reverse_cons, ih]
      simp [digitBit]

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}

/-- Compute the reversal of a block index using its bounded fixed-width code. -/
theorem WordTime.reverseBlock {h v : I → ℕ}
    (ht : WordTime x (fun i => marks (h i))) (vt : WordTime x (fun i => marks (v i)))
    (size : WordTime x (fun i => marks (2^(h i)))) :
    WordTime x (fun i => marks (Andreev.Bit.reverseBlock (h i) (v i))) := by
  let e (i : I) := Numbering.fin (2 ^ h i)
  let a (i : I) : Fin (2 ^ h i) := ⟨Andreev.Bit.reverseBlock (h i) (v i), reverseBlock_lt _ _⟩
  let p (i : I) (j : Fin (2 ^ h i)) := widthBits j.val (h i) = (widthBits (v i) (h i)).reverse
  have count : SizeTime x e := size
  have test : TestTime x e p := by
    refine TestTime.build p count ?_
    intro J B _ y s j env arg
    have rank : WordTime y (fun t => marks (j t).val) := arg
    have width := env.trans (ht.reindex s)
    have digits := (env.trans (vt.reindex s)).widthCode width
    have cmp := (rank.widthCode width).listEq (digits.trans (WordTime.reverse _))
    exact cmp.congr (fun _ => rfl) (fun _ => by simp [p, truthBit])
  have result : ValueTime x e a := by
    apply test.unique count
    intro i j
    dsimp only [p]
    rw [← widthBits_reverseBlock]
    exact ⟨fun eq => Fin.ext (widthBits_inj j.isLt (a i).isLt eq), fun eq => by rw [eq]⟩
  exact result

#print axioms Andreev.Bit.WordTime.reverseBlock

end Andreev.Bit
