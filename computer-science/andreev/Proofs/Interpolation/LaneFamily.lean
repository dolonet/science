import NetworkLane
import SignalOrder

namespace Andreev.Bit

variable {d : ℕ}


private theorem scale_step {h : ℕ} (hh : h + 1 ≤ d) :
    2 ^ (d - h) = 2 * 2 ^ (d - (h + 1)) := by
  rw [show d - h = d - (h + 1) + 1 by omega, pow_succ, Nat.mul_comm]

private theorem bool_toNat_lt_two (b : Bool) : b.toNat < 2 := by
  cases b <;> decide

private theorem restore_parity (n : ℕ) :
    2 * (n / 2) + (decide (n % 2 = 1)).toNat = n := by
  by_cases hn : n % 2 = 1
  · rw [decide_eq_true hn]
    change 2 * (n / 2) + 1 = n
    omega
  · rw [decide_eq_false hn]
    change 2 * (n / 2) + 0 = n
    omega

/-- Descend to the selected child copy and merge the two adjacent positions. -/
def Lane.child (a : Lane d) (l : 0 < a.h) (b : Bool) : Lane d where
  h := a.h - 1
  v := 2 * a.v + b.toNat
  j := a.j / 2
  level := by have := a.level; omega
  path := by
    have hh : a.h - 1 + 1 = a.h := by omega
    rw [scale_step (h := a.h - 1) (by rw [hh]; exact a.level), hh]
    have := a.path
    have := bool_toNat_lt_two b
    omega
  pos := by
    have hh : a.h - 1 + 1 = a.h := by omega
    have hj := a.pos
    rw [← hh, portWidth_succ] at hj
    omega

/-- Ascend to the parent copy and choose one of the two parent positions. -/
def Lane.parent (a : Lane d) (l : a.h < d) (b : Bool) : Lane d where
  h := a.h + 1
  v := a.v / 2
  j := 2 * a.j + b.toNat
  level := by omega
  path := by
    have hv := a.path
    rw [scale_step (h := a.h) (by omega)] at hv
    omega
  pos := by
    rw [portWidth_succ]
    have := a.pos
    have := bool_toNat_lt_two b
    omega

theorem Lane.parent_child (a : Lane d) (l : 0 < a.h) (b : Bool) :
    (a.child l b).parent (by
      change a.h - 1 < d
      have := a.level
      omega) (decide (a.j % 2 = 1)) = a := by
  apply Lane.ext
  · change a.h - 1 + 1 = a.h
    omega
  · change (2 * a.v + b.toNat) / 2 = a.v
    have := bool_toNat_lt_two b
    omega
  · exact restore_parity a.j

theorem Lane.child_parent (a : Lane d) (l : a.h < d) (b : Bool) :
    (a.parent l b).child (Nat.zero_lt_succ a.h) (decide (a.v % 2 = 1)) = a := by
  apply Lane.ext
  · rfl
  · exact restore_parity a.v
  · change (2 * a.j + b.toNat) / 2 = a.j
    have := bool_toNat_lt_two b
    omega

theorem Lane.returnKey_child_lt (a : Lane d) (l : 0 < a.h) (b : Bool) :
    returnKey d (a.child l b).h (a.child l b).j < returnKey d a.h a.j := by
  have hh : a.h - 1 + 1 = a.h := by omega
  have hb : a.h - 1 + 1 ≤ d := hh ▸ a.level
  change returnKey d (a.h - 1) (a.j / 2) < returnKey d a.h a.j
  simpa only [hh] using returnKey_parent_lt d (a.h - 1) a.j hb

theorem Lane.sourceKey_lt_child (a : Lane d) (l : 0 < a.h) (b : Bool) :
    sourceKey d a.h a.j < sourceKey d (a.child l b).h (a.child l b).j := by
  have hh : a.h - 1 + 1 = a.h := by omega
  have hb : a.h - 1 + 1 ≤ d := hh ▸ a.level
  change sourceKey d a.h a.j < sourceKey d (a.h - 1) (a.j / 2)
  simpa only [hh] using sourceKey_lt_parent d (a.h - 1) a.j hb

theorem Lane.returnKey_lt_parent (a : Lane d) (l : a.h < d) (b : Bool) :
    returnKey d a.h a.j < returnKey d (a.parent l b).h (a.parent l b).j := by
  have hb : (2 * a.j + b.toNat) / 2 = a.j := by
    have := bool_toNat_lt_two b
    omega
  change returnKey d a.h a.j < returnKey d (a.h + 1) (2 * a.j + b.toNat)
  simpa only [hb] using returnKey_parent_lt d a.h (2 * a.j + b.toNat) (by omega)

theorem Lane.sourceKey_parent_lt (a : Lane d) (l : a.h < d) (b : Bool) :
    sourceKey d (a.parent l b).h (a.parent l b).j < sourceKey d a.h a.j := by
  have hb : (2 * a.j + b.toNat) / 2 = a.j := by
    have := bool_toNat_lt_two b
    omega
  change sourceKey d (a.h + 1) (2 * a.j + b.toNat) < sourceKey d a.h a.j
  simpa only [hb] using sourceKey_lt_parent d a.h (2 * a.j + b.toNat) (by omega)

#print axioms Lane.child
#print axioms Lane.parent
#print axioms Lane.parent_child
#print axioms Lane.child_parent
#print axioms Lane.returnKey_child_lt
#print axioms Lane.sourceKey_lt_child
#print axioms Lane.returnKey_lt_parent
#print axioms Lane.sourceKey_parent_lt

end Andreev.Bit
