import BlockSpec

namespace Andreev.Unroll

variable {g n r j : ℕ}

def total (n g r : ℕ) := n+1+g*r

def atGate (n g t i : ℕ) := n+1+g*t+i

def lastGate (n g t : ℕ) := atGate n g t (g-1)

def wire (n g a : ℕ) := if a ≤ n then a else lastGate n g (a-(n+1))

theorem atGate_lt (n : ℕ) (t : Fin r) (i : Fin g) :
    atGate n g t.val i.val < total n g r := by
  have h := Nat.mul_le_mul_left g t.isLt
  rw [Nat.mul_succ] at h
  unfold atGate total
  omega

theorem wire_lt (hg : 0 < g) {a t : ℕ} (h : a < n+1+t) :
    wire n g a < n+1+g*t := by
  unfold wire lastGate atGate
  split
  · rename_i hle; exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right _ _))
  · have e := Nat.mul_le_mul_left g (show a-(n+1)+1 ≤ t by omega)
    rw [Nat.mul_succ] at e
    omega

def whichBlock (n g j : ℕ) := (j-(n+1))/g
def withinBlock (n g j : ℕ) := (j-(n+1))%g

theorem whichBlock_lt (hg : 0 < g) (hj : n < j) (h : j < total n g r) :
    whichBlock n g j < r := by
  rw [whichBlock,Nat.div_lt_iff_lt_mul hg,Nat.mul_comm r]
  unfold total at h
  omega

theorem recover_address (g : ℕ) (h : n < j) :
    j = atGate n g (whichBlock n g j) (withinBlock n g j) := by
  unfold atGate whichBlock withinBlock
  have := Nat.div_add_mod (j-(n+1)) g
  omega

theorem atGate_parts (n t : ℕ) (i : Fin g) :
    whichBlock n g (atGate n g t i.val) = t ∧
    withinBlock n g (atGate n g t i.val) = i.val := by
  have hg : 0 < g := Nat.zero_lt_of_lt i.isLt
  have h : atGate n g t i.val - (n+1) = g*t+i.val := by rw [atGate,Nat.add_assoc (n+1),Nat.add_sub_cancel_left]
  rw [whichBlock,withinBlock,h,Nat.mul_add_div hg,Nat.div_eq_of_lt i.isLt,
    Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]
  simp

theorem lastGate_output (n : ℕ) (hg : 0 < g) (hr : 0 < r) :
    lastGate n g (r-1) = total n g r - 1 := by
  unfold lastGate atGate total
  have h : g*((r-1)+1) = g*r := by rw [Nat.sub_add_cancel hr]
  rw [Nat.mul_succ] at h
  rw [← h, ← Nat.add_assoc, Nat.add_sub_assoc hg]

#print axioms atGate_lt
#print axioms wire_lt
#print axioms whichBlock_lt
#print axioms recover_address
#print axioms atGate_parts
#print axioms lastGate_output

end Andreev.Unroll
