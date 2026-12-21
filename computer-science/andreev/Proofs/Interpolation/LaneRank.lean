import NetworkLane

namespace Andreev.Bit

variable {d : ℕ}

private theorem Lane.offset_lt (a : Lane d) :
    a.v * portWidth a.h + a.j < portWidth d := by
  calc
    a.v * portWidth a.h + a.j < (a.v + 1) * portWidth a.h := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left a.pos _
    _ ≤ 2^(d-a.h) * portWidth a.h :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt a.path)
    _ = portWidth d := path_width a.level

/-- Number the lanes first by height, then by path, then by position. -/
def Lane.rank (a : Lane d) : Fin (laneSize d) :=
  ⟨a.h * portWidth d + (a.v * portWidth a.h + a.j), by
    calc
      _ < (a.h + 1) * portWidth d := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left a.offset_lt _
      _ ≤ laneSize d := Nat.mul_le_mul_right _ (Nat.succ_le_succ a.level)⟩

theorem Lane.rank_height (a : Lane d) : a.rank.val / portWidth d = a.h := by
  change (a.h * portWidth d + _) / portWidth d = a.h
  rw [Nat.mul_comm a.h, Nat.mul_add_div (portWidth_pos d), Nat.div_eq_of_lt a.offset_lt,
    Nat.add_zero]

private theorem Lane.rank_offset (a : Lane d) :
    a.rank.val % portWidth d = a.v * portWidth a.h + a.j := by
  change (a.h * portWidth d + _) % portWidth d = _
  rw [Nat.mul_comm a.h, Nat.mul_add_mod, Nat.mod_eq_of_lt a.offset_lt]

theorem Lane.rank_path (a : Lane d) :
    a.rank.val % portWidth d / portWidth a.h = a.v := by
  rw [a.rank_offset, Nat.mul_comm a.v, Nat.mul_add_div (portWidth_pos a.h),
    Nat.div_eq_of_lt a.pos, Nat.add_zero]

theorem Lane.rank_pos (a : Lane d) :
    a.rank.val % portWidth d % portWidth a.h = a.j := by
  rw [a.rank_offset, Nat.mul_comm a.v, Nat.mul_add_mod, Nat.mod_eq_of_lt a.pos]

private def laneOfRank (i : Fin (laneSize d)) : Lane d := by
  let h := i.val / portWidth d
  let r := i.val % portWidth d
  have level : h ≤ d :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (portWidth_pos d)).2 i.isLt)
  have path : r / portWidth h < 2^(d-h) := by
    apply (Nat.div_lt_iff_lt_mul (portWidth_pos h)).2
    rw [path_width level]
    exact Nat.mod_lt _ (portWidth_pos d)
  exact ⟨h, r / portWidth h, r % portWidth h, level, path,
    Nat.mod_lt _ (portWidth_pos h)⟩

def laneEquiv (d : ℕ) : Fin (laneSize d) ≃ Lane d where
  toFun := laneOfRank
  invFun := Lane.rank
  left_inv i := by
    apply Fin.ext
    change i.val / portWidth d * portWidth d +
      (i.val % portWidth d / portWidth (i.val / portWidth d) *
        portWidth (i.val / portWidth d) +
        i.val % portWidth d % portWidth (i.val / portWidth d)) = i.val
    rw [Nat.mul_comm (i.val % portWidth d / _), Nat.div_add_mod,
      Nat.mul_comm (i.val / portWidth d), Nat.div_add_mod]
  right_inv a := by
    apply Lane.ext
    · exact a.rank_height
    · change a.rank.val % portWidth d / portWidth (a.rank.val / portWidth d) = a.v
      rw [a.rank_height]
      exact a.rank_path
    · change a.rank.val % portWidth d % portWidth (a.rank.val / portWidth d) = a.j
      rw [a.rank_height]
      exact a.rank_pos

instance instFintypeLane (d : ℕ) : Fintype (Lane d) := Fintype.ofEquiv _ (laneEquiv d)

#print axioms Lane.rank
#print axioms Lane.rank_height
#print axioms Lane.rank_path
#print axioms Lane.rank_pos
#print axioms laneEquiv
#print axioms instFintypeLane

end Andreev.Bit
