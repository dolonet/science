import DegreeWindow

namespace Andreev.Network

/-- Eventual degree room on the repeated squares gives a quadratic window. -/
theorem square_window (p : ℕ) [hp : Fact p.Prime] (k : ℕ → ℕ)
    {θ : ℝ} (pos : 0 < θ) (small : θ < 1) (N : ℕ)
    (gap : ∀ j : ℕ, N ≤ j → let q := p^(2^j : ℕ);
      (q : ℝ)^θ ≤ min ((k q : ℝ)+1) ((q : ℝ)-k q)) :
    DegreeWindow (fun j => Fintype.card (DG29.NW.extIndex p j)) k := by
  let size (j : ℕ) := p^(2^j : ℕ)
  have size_mono : Monotone size := fun _ _ h =>
    Nat.pow_le_pow_right hp.out.pos (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  refine ⟨2, θ, by norm_num, pos, small, max 3 (size N + 1), ?_⟩
  intro t ht
  obtain ⟨three, start⟩ := max_le_iff.mp ht
  have existsIndex : ∃ j, t ≤ size j :=
    ⟨t, (Nat.lt_two_pow t).le.trans (Nat.lt_pow_self hp.out.one_lt (2^t)).le⟩
  let j := Nat.find existsIndex
  have low : t ≤ size j := Nat.find_spec existsIndex
  have after : N < j := by
    by_contra! h
    exact (not_le_of_gt (Nat.lt_of_succ_le start)) (low.trans (size_mono h))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j = m+1 := ⟨j-1, by omega⟩
  have prev : size m < t :=
    Nat.lt_of_not_ge (Nat.find_min existsIndex (show m < j by omega))
  have square : size j = size m ^ 2 := by
    rw [hm]
    change p ^ (2 ^ (m+1) : ℕ) = (p ^ (2^m : ℕ)) ^ 2
    rw [pow_succ (2 : ℕ) m, pow_mul]
  have high : size j ≤ t^2 := by
    rw [square]
    exact Nat.pow_le_pow_left prev.le 2
  have card := DG29.NW.extIndex_at_power p (rfl : size j = p^(2^j : ℕ))
    (three.trans low)
  refine ⟨size j - 3, ?_⟩
  dsimp only
  rw [card]
  refine ⟨low, ?_, gap j after.le⟩
  rw [Real.rpow_two]
  exact_mod_cast high

#print axioms Andreev.Network.square_window

end Andreev.Network
