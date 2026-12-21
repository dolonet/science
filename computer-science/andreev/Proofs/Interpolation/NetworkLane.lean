import FixedSetting
import PathSend
import PathReturn

namespace Andreev.Bit

/-- A position in one copy of the network at one height. -/
@[ext] structure Lane (d : ℕ) where
  h : ℕ
  v : ℕ
  j : ℕ
  level : h ≤ d
  path : v < 2^(d-h)
  pos : j < portWidth h

variable {d : ℕ}

def Lane.index (a : Lane d) : Fin (portWidth a.h) := ⟨a.j,a.pos⟩

def Lane.root (j : Fin (portWidth d)) : Lane d :=
  ⟨d,0,j.val,le_rfl,by simp,j.isLt⟩

def laneSize (d : ℕ) := (d+1)*portWidth d

theorem path_width {h : ℕ} (le : h ≤ d) :
    2^(d-h) * portWidth h = portWidth d := by
  unfold portWidth
  rw [Nat.mul_left_comm, ← pow_add, Nat.sub_add_cancel le]

theorem portWidth_pos (h : ℕ) : 0 < portWidth h := by
  unfold portWidth
  positivity

#print axioms Lane.root
#print axioms path_width
#print axioms portWidth_pos

end Andreev.Bit
