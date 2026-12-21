import NearCompleteness
import CubeGap
import CubeCapTime

namespace Andreev.Bit

/-- The ceiling of the real cube root gives the gap for every characteristic. -/
theorem cube_complete (p : ℕ) [hp : Fact p.Prime] (nz : Bool) :
    DecisionComplete (matrixExists (.powers p) nz cubeCap) ∧
      CountingComplete (matrixCount (.powers p) nz cubeCap) :=
  near_complete p nz (θ := 1/3) (by norm_num) cubeCap_time
    (fun h _ => cubeCap_below _ (pow_pos hp.out.pos h)) 8 (fun _ => cube_gap _)

theorem binary_cube_complete (nz : Bool) :
    DecisionComplete (matrixExists (.powers 2) nz cubeCap) ∧
      CountingComplete (matrixCount (.powers 2) nz cubeCap) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact cube_complete 2 nz

#print axioms cube_complete
#print axioms binary_cube_complete

end Andreev.Bit
