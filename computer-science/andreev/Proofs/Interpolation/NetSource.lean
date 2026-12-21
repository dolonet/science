import NetSend
import NetRoot

namespace Andreev.Bit

variable {s d h v : ℕ}

def Lane.top (a : Lane d) : Fin (portWidth d) :=
  ⟨a.j, lt_of_lt_of_le a.pos (portWidth_mono a.level)⟩

def netSource (s : ℕ) (a : Lane d) : NetRule s d (sourceKey d a.h a.j) :=
  if lt : a.h < d then netSend s a lt
  else
    { wire := (netRoot s a.top).wire
      table := (netRoot s a.top).table
      earlier := by
        have eq : a.h = d := Nat.le_antisymm a.level (Nat.le_of_not_gt lt)
        rw [eq]
        exact (netRoot s a.top).earlier }

theorem netSource_top (σ : Setting s d) (x : Fin s → Bool) (z : NetVertex s d → Bool)
    (j : Fin (portWidth d)) :
    (netSource s (Lane.root j)).run (Fin.append σ x) z =
      rootSource x (decodeProgram σ).op (fun i => netR z (Lane.root i)) j := by
  rw [netSource,dif_neg (show ¬(Lane.root j).h < d from Nat.lt_irrefl d)]
  exact netRoot_run σ x z j

theorem netSource_below (σ : Setting s d) (x : Fin s → Bool) (z : NetVertex s d → Bool)
    (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (b : Bool) (i : Fin (portWidth h)) :
    (netSource s (atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt b) i)).run
      (Fin.append σ x) z =
    (decodeProgram σ).graph.toChild h v (fun j => netS z (atLane ht vt j)) b i := by
  rw [netSource,dif_pos (show (atLane (Nat.le_of_succ_le ht)
    (portPath_valid ht vt b) i).h < d from ht)]
  exact netSend_run σ x z ht vt b i

#print axioms netSource
#print axioms netSource_top
#print axioms netSource_below

end Andreev.Bit
