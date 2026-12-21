import PointBound
import SearchNumber

namespace Andreev.Bit

private theorem sign_size_le (d q m : ℕ) :
    ⌈16 * (d : ℝ) * Real.sqrt q⌉₊ ≤ m ↔ (16 * d) ^ 2 * q ≤ m ^ 2 := by
  have hd : 0 ≤ 16 * (d : ℝ) * Real.sqrt q := by positivity
  have hm : 0 ≤ (m : ℝ) := by positivity
  have hs : (16 * (d : ℝ) * Real.sqrt q) ^ 2 = (16 * (d : ℝ)) ^ 2 * q := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [Nat.ceil_le, ← abs_of_nonneg hd, ← abs_of_nonneg hm, ← sq_le_sq, hs]
  exact_mod_cast Iff.rfl

/-- Compute the sign-test size by finding the first index that passes a squared comparison. -/
theorem sign_size_time {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {d q : I → ℕ}
    (size : WordTime x (fun i => marks (d i)))
    (order : WordTime x (fun i => marks (q i)))
    (below : ∀ i, ⌈16 * (d i : ℝ) * Real.sqrt (q i)⌉₊ < q i) :
    WordTime x (fun i => marks ⌈16 * (d i : ℝ) * Real.sqrt (q i)⌉₊) := by
  let e (i : I) := Numbering.fin (q i)
  let p (i : I) (m : Fin (q i)) := (16 * d i) ^ 2 * q i ≤ m.val ^ 2
  let target (i : I) : Fin (q i) := ⟨_, below i⟩
  have hit (i : I) : p i (target i) := (sign_size_le _ _ _).mp le_rfl
  have witness (i : I) : ∃ m, p i m := ⟨target i, hit i⟩
  have bound := (WordTime.fixed x (marks 16)).mul size
  have lhs := (bound.mul bound).mul order
  have table : TestTime x e p := by
    let J := (i : I) × Fin (q i)
    let old (j : J) := x j.1
    let pos (j : J) := marks j.2.val
    have left := (WordTime.fst old pos).trans (lhs.reindex Sigma.fst)
    have index := WordTime.snd old pos
    refine WordTime.tabulate (fun i m => truthBit (p i m)) order ?_
    refine (left.le (index.mul index)).congr (fun _ => rfl) ?_
    intro j
    simp [p, pow_two, truthBit]
  have result : ValueTime x e (fun i => (e i).first (p i) (witness i)) :=
    table.first order witness
  refine result.congr (fun _ => rfl) ?_
  intro i
  apply congrArg marks
  have lower := (sign_size_le _ _ _).mpr ((e i).first_spec (p i) (witness i))
  have upper := (e i).first_min (p i) (witness i) (hit i)
  exact le_antisymm upper lower

#print axioms Andreev.Bit.sign_size_time

end Andreev.Bit
