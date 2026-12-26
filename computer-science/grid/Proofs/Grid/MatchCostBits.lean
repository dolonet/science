import Grid.MatchCostPolynomial

/-! Address values are bounded by input length in bits, not by their
numeric maximum. The printed budget has a delimiter and the remaining
payload is exactly the truth table. -/
namespace Grid.MatchCost
open Complexity.ThreeSAT

theorem literal_bits_fit {xs : List Token} {a A : ℕ} {p : Bool} {ls : List RawLiteral}
    (ha : a < A) (h : readLiterals xs a p = some ls) {t : RawLiteral} (ht : t ∈ ls) :
    t.1 < A*2^xs.length := by
  induction xs generalizing a A p ls with
  | nil =>
    cases p <;> simp [readLiterals] at h
    subst ls
    contradiction
  | cons x xs ih =>
    cases x with
    | digit b =>
      have hb : b.toNat ≤ 1 := by cases b <;> decide
      have hh : 2*a+b.toNat < 2*A := by omega
      have he := ih hh (by simpa only [readLiterals] using h) ht
      simpa only [List.length_cons,pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using he
    | sign b =>
      cases he : readLiterals xs 0 false with
      | none => simp [readLiterals,he] at h
      | some r =>
        simp only [readLiterals,he] at h
        change some ((a,b)::r) = some ls at h
        injection h with h
        subst ls
        have hcap : A ≤ A*2^(xs.length+1) :=
          Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        rcases List.mem_cons.mp ht with rfl|ht
        · exact ha.trans_le hcap
        · exact (ih (a:=0) (A:=A) (by omega) he ht).trans_le
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

theorem binary_literal_width {bits : List Bool} {xs : List Token} {ls : List RawLiteral}
    (h : decodeTokens bits = some xs) (hl : readLiterals xs 0 false = some ls)
    {t : RawLiteral} (ht : t ∈ ls) : t.1.size ≤ bits.length := by
  have hw := literal_bits_fit (A:=1) (by decide) hl ht
  rw [one_mul] at hw
  have hlen := decoded_length h
  exact Nat.size_le.mpr (hw.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem encodeTokens_length (xs : List Token) : (encodeTokens xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (a.bits ++ encodeTokens xs).length = 2*(xs.length+1)
    rw [List.length_append,ih,Nat.mul_succ,Nat.add_comm]
    cases a <;> rfl

theorem printInstance_length (o : List Bool × ℕ) :
    (printInstance o).length = 2*(o.2.size+1)+o.1.length := by
  simp [printInstance,encodeTokens_length,budgetWord]

theorem parsed_reduction {bits : List Bool} {cs : List RawClause}
    (h : parseBits bits = some cs) (full : Bool) :
    let O := ThreeMatching.generatedRow (inputFormula cs)
    (printed bits).1 = some (printInstance (ThreeMatching.generatedRowBits (inputFormula cs),O.2.2)) ∧
    (Sat (inputFormula cs) ↔ Certificate.Dictionary (Complexity.Row.cells O.1) full
      (Complexity.Row.rowTable (fun x => O.2.1 x = true)) O.2.2) := by
  refine ⟨?_,ThreeMatching.generated_row_search_reduction (inputFormula cs) full⟩
  simp only [printed,runMeter_exact h]
  rfl

end Grid.MatchCost
