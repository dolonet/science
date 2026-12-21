import PortNetwork

namespace Andreev.Bit

def ForwardMatch.blank (n : ℕ) : ForwardMatch n :=
  ⟨fun _ _ => False, fun _ _ h => h.elim,
    fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩

/-- A path is written in binary with the latest color at the low end.
The initial zeros belong to the path even though its value forgets them. -/
noncomputable def ForwardMatch.atPath {d : ℕ} (p : ForwardMatch (portWidth d))
    (h v : ℕ) : ForwardMatch (portWidth h) :=
  if h < d then
    (p.atPath (h+1) (v/2)).child (decide (v%2 = 1)) (portWidth h)
  else if e : d = h then e ▸ p else ForwardMatch.blank _
termination_by d - h

theorem ForwardMatch.atRoot {d : ℕ} (p : ForwardMatch (portWidth d)) (v : ℕ) :
    p.atPath d v = p := by
  rw [atPath]
  simp

theorem ForwardMatch.atBranch {d : ℕ} (p : ForwardMatch (portWidth d))
    {h : ℕ} (lt : h < d) (v : ℕ) (b : Bool) :
    p.atPath h (portPath v b) = (p.atPath (h+1) v).child b (portWidth h) := by
  have div : portPath v b / 2 = v := by
    cases b <;> simp [portPath, Bool.toNat]
    omega
  have rem : decide (portPath v b % 2 = 1) = b := by
    cases b <;> simp [portPath, Bool.toNat]
    omega
  rw [atPath, if_pos lt, div, rem]

#print axioms ForwardMatch.atPath
#print axioms ForwardMatch.atRoot
#print axioms ForwardMatch.atBranch

end Andreev.Bit
