import WidthBits

namespace Andreev.Bit

private theorem lt_two_pow_iff_high_bits_zero {n l a : ℕ} (bound : n < 2 ^ l) :
    n < 2 ^ a ↔ ∀ j : Fin l, a ≤ j.val → digitBit n j.val = false := by
  constructor
  · intro hn j hj
    have hpow : 2 ^ a ≤ 2 ^ j.val := Nat.pow_le_pow_right (by decide) hj
    simp [digitBit, Nat.div_eq_of_lt (hn.trans_le hpow)]
  · induction l with
    | zero =>
      intro _
      have hn : n = 0 := by simpa using bound
      simp [hn, pow_pos (by decide : 0 < (2 : ℕ)) a]
    | succ l ih =>
      intro zeros
      by_cases ha : a ≤ l
      · have top := zeros ⟨l, Nat.lt_succ_self l⟩ ha
        have hpow : 0 < (2 : ℕ) ^ l := pow_pos (by decide) l
        have hquot : n / 2 ^ l < 2 :=
          (Nat.div_lt_iff_lt_mul hpow).2 (by simpa [pow_succ, Nat.mul_comm] using bound)
        have hzero : n / 2 ^ l = 0 := by
          have hne : ¬ n / 2 ^ l % 2 = 1 := of_decide_eq_false top
          rw [Nat.mod_eq_of_lt hquot] at hne
          generalize n / 2 ^ l = q at hquot hne ⊢
          omega
        have hlt : n < 2 ^ l := by
          have hquotOne : n / 2 ^ l < 1 := by rw [hzero]; decide
          simpa using (Nat.div_lt_iff_lt_mul hpow).1 hquotOne
        exact ih hlt (fun j hj => zeros j.castSucc hj)
      · exact bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}

/-- Compare a bounded binary word with a power of two by checking its high bits. -/
theorem WordTime.ltTwoPow {n l a : I → ℕ}
    (digits : WordTime x (fun t => widthBits (n t) (l t)))
    (exp : WordTime x (fun t => marks (a t)))
    (bound : ∀ t, n t < 2 ^ l t) :
    WordTime x (fun t => [decide (n t < 2 ^ a t)]) := by
  let test (t : I) (j : Fin (l t)) := decide (j.val < a t) || !digitBit (n t) j.val
  have count : WordTime x (fun t => marks (l t)) := by
    simpa only [widthBits_length] using digits.trans (WordTime.length _)
  let K := (t : I) × Fin (l t)
  let env := fun k : K => x k.1
  let index := fun k : K => marks k.2.val
  have below := (WordTime.snd env index).lt
    ((WordTime.fst env index).trans (exp.reindex Sigma.fst))
  have read := WordTime.ofFn (fun (k : K) j => digitBit (n k.1) j.val)
    (fun k => k.2) ((WordTime.fst env index).trans (digits.reindex Sigma.fst))
    (WordTime.snd env index)
  have elem : WordTime (fun k : K => wordPair (env k) (index k))
      (fun k => [test k.1 k.2]) := by
    refine (below.cond (WordTime.fixed _ [true])
      (read.trans (WordTime.symbol _ (fun b => [!b])))).congr (fun _ => rfl) ?_
    intro k
    by_cases h : k.2.val < a k.1 <;> simp [h, test]
  refine (WordTime.allFin test count elem).congr (fun _ => rfl) ?_
  intro t
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, lt_two_pow_iff_high_bits_zero (bound t), List.all_eq_true]
  simp only [List.mem_finRange, forall_const]
  constructor
  · intro h j hj
    simpa [test, Nat.not_lt_of_ge hj] using h j
  · intro h j
    by_cases hj : j.val < a t
    · simp [test, hj]
    · simp [test, hj, h j (Nat.le_of_not_gt hj)]

private theorem digitBit_one (j : ℕ) : digitBit 1 j = decide (j = 0) := by
  cases j with
  | zero => rfl
  | succ j =>
    have hpow : 0 < (2 : ℕ) ^ j := pow_pos (by decide) j
    have hlt : 1 < (2 : ℕ) ^ (j + 1) := by
      rw [pow_succ]
      omega
    simp [digitBit, Nat.div_eq_of_lt hlt]

/-- Write one in a binary word of the given width. -/
theorem WordTime.oneBits {l : I → ℕ} (size : WordTime x (fun t => marks (l t))) :
    WordTime x (fun t => widthBits 1 (l t)) := by
  let K := (t : I) × Fin (l t)
  have elem : WordTime (fun k : K => wordPair (x k.1) (marks k.2.val))
      (fun k => [digitBit 1 k.2.val]) := by
    refine ((WordTime.snd (fun k : K => x k.1) (fun k => marks k.2.val)).trans
      (WordTime.testEmpty _ (fun b => [b]))).congr (fun _ => rfl) ?_
    intro k
    rw [digitBit_one]
    cases k.2.val <;> rfl
  refine (WordTime.rangeBind (fun _ j => [digitBit 1 j.val]) size elem).congr
    (fun _ => rfl) ?_
  intro t
  rw [widthBits, List.ofFn_eq_map]
  exact List.bind_pure_eq_map (fun j : Fin (l t) => digitBit 1 j.val) _

#print axioms WordTime.ltTwoPow
#print axioms WordTime.oneBits

end Andreev.Bit
