import SortClock

namespace Andreev.Direct

private theorem finish_block {d h : ℕ} (hd : 0 < d) (hh : h + 1 ≤ d) (x : ℕ → ℕ)
    (k : ℕ) (hk : k ≤ d) :
    mergeLayers (h + 1) (min (d - k) (h + 1)) (history d x (h * d + k)) =
      mergeLayers (h + 1) (h + 1) (history d x (h * d)) := by
  induction k with
  | zero => simp [Nat.min_eq_right hh]
  | succ k ih =>
    have beforeEnd : k < d := by omega
    have group : groupAt d (h * d + k) = h + 1 := by
      simp [groupAt, Nat.mul_comm h d, Nat.mul_add_div hd, Nat.div_eq_of_lt beforeEnd]
    have level : levelAt d (h * d + k) = d - (k + 1) := by
      simp only [levelAt, Nat.mul_comm h d, Nat.mul_add_mod, Nat.mod_eq_of_lt beforeEnd]
      omega
    have remaining : d - k = d - (k + 1) + 1 := by omega
    have previous := ih (Nat.le_of_lt beforeEnd)
    rw [Nat.add_succ (h * d) k, history, clockStep, group, level]
    by_cases active : d - (k + 1) < h + 1
    · have currentMin : min (d - (k + 1)) (h + 1) = d - (k + 1) :=
        Nat.min_eq_left (by omega)
      have previousMin : min (d - k) (h + 1) = d - k :=
        Nat.min_eq_left (by omega)
      rw [previousMin, remaining, mergeLayers] at previous
      simpa only [if_pos active, currentMin] using previous
    · have currentMin : min (d - (k + 1)) (h + 1) = h + 1 :=
        Nat.min_eq_right (by omega)
      have previousMin : min (d - k) (h + 1) = h + 1 :=
        Nat.min_eq_right (by omega)
      rw [previousMin] at previous
      simpa only [if_neg active, currentMin] using previous

theorem sort_schedule {d : ℕ} (hd : 0 < d) (x : ℕ → ℕ) :
    history d x (d^2) = sortLayers d x := by
  have blocks (h : ℕ) (hh : h ≤ d) : history d x (h * d) = sortLayers h x := by
    induction h with
    | zero => simp [history, sortLayers]
    | succ h ih =>
      have finish := finish_block hd hh x d (Nat.le_refl d)
      rw [Nat.sub_self, Nat.zero_min, mergeLayers, ← Nat.succ_mul] at finish
      rw [finish, ih (by omega), sortLayers]
  simpa only [pow_two] using blocks d (Nat.le_refl d)

#print axioms Andreev.Direct.sort_schedule

end Andreev.Direct
