import CubeCap

namespace Andreev.Bit

theorem cubeRootCeil_le (q m : ℕ) :
    ⌈(q : ℝ) ^ (1 / 3 : ℝ)⌉₊ ≤ m ↔ q ≤ m ^ 3 := by
  rw [Nat.ceil_le]
  have root : ((m : ℝ) ^ 3) ^ (1 / 3 : ℝ) = m := by
    simpa only [one_div] using
      Real.pow_rpow_inv_natCast (x := (m : ℝ)) (n := 3) (by positivity) (by decide)
  rw [← root, Real.rpow_le_rpow_iff (by positivity) (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

/-- Compute the cube-root cap by scanning the integer cube comparisons. -/
theorem cubeCap_time : WordTime marks (fun q => marks (cubeCap q)) := by
  let e (q : ℕ) := Numbering.fin (q + 1)
  let p (q : ℕ) (m : Fin (q + 1)) := q ≤ m.val ^ 3
  let root (q : ℕ) := ⌈(q : ℝ) ^ (1 / 3 : ℝ)⌉₊
  have bound (q : ℕ) : root q ≤ q := by
    apply (cubeRootCeil_le q q).mpr
    cases q with
    | zero => decide
    | succ q =>
      rw [pow_succ]
      exact Nat.le_mul_of_pos_left _ (by positivity)
  let target (q : ℕ) : Fin (q + 1) := ⟨root q, Nat.lt_succ_of_le (bound q)⟩
  have hit (q : ℕ) : p q (target q) := (cubeRootCeil_le _ _).mp le_rfl
  have witness (q : ℕ) : ∃ m, p q m := ⟨target q, hit q⟩
  have input : WordTime marks marks := by simpa only [marks_length] using WordTime.length marks
  have count : WordTime marks (fun q => marks (q + 1)) :=
    input.add (WordTime.fixed marks (marks 1))
  have table : TestTime marks e p := by
    let J := (q : ℕ) × Fin (q + 1)
    let old (j : J) := marks j.1
    let pos (j : J) := marks j.2.val
    have order := WordTime.fst old pos
    have index := WordTime.snd old pos
    refine WordTime.tabulate (fun q m => truthBit (p q m)) count ?_
    refine (order.le ((index.mul index).mul index)).congr (fun _ => rfl) ?_
    intro j
    simp [p, pow_succ, truthBit]
  have result : ValueTime marks e (fun q => (e q).first (p q) (witness q)) :=
    table.first count witness
  have rootTime : WordTime marks (fun q => marks (root q)) := by
    refine result.congr (fun _ => rfl) ?_
    intro q
    apply congrArg marks
    have lower := (cubeRootCeil_le _ _).mpr ((e q).first_spec (p q) (witness q))
    have upper := (e q).first_min (p q) (witness q) (hit q)
    exact le_antisymm upper lower
  exact input.sub rootTime

#print axioms Andreev.Bit.cubeRootCeil_le
#print axioms Andreev.Bit.cubeCap_time

end Andreev.Bit
