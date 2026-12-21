import FamilyTime

namespace Andreev.Bit

theorem programCount_lower (s : CircuitSize) :
    s.val * (Nat.log 2 s.val + 1) ≤ programCount s := by
  have height : Nat.log 2 s.val + 1 ≤ networkDepth s.val + 1 := by
    unfold networkDepth
    omega
  have width : s.val ≤ portWidth (networkDepth s.val) := by
    have capacity := network_big s.val
    unfold portWidth
    omega
  calc
    s.val * (Nat.log 2 s.val + 1) ≤
        portWidth (networkDepth s.val) * (networkDepth s.val + 1) :=
      Nat.mul_le_mul width height
    _ = laneSize (networkDepth s.val) := Nat.mul_comm _ _
    _ ≤ programCount s := by
      rw [programCount, programSize_eq]
      have lanes : laneSize (networkDepth s.val) ≤ 4 * laneSize (networkDepth s.val) := by
        omega
      exact (lanes.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

def universalGap (u : UniversalFamily) : ℕ := 2^40 * (u.factor + 1)

theorem universalGap_pos (u : UniversalFamily) : 1 ≤ universalGap u := by
  show 0 < universalGap u
  unfold universalGap
  positivity

theorem universalGap_le (u : UniversalFamily) (s : CircuitSize) :
    2^40 * u.gates s ≤ universalGap u * (s.val * (Nat.log 2 s.val + 1)) := by
  unfold universalGap
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact (u.size s).trans (Nat.mul_le_mul_right _ (Nat.le_succ u.factor))

theorem universalSize_ge (u : UniversalFamily) (s : CircuitSize) : 2 ≤ u.gates s :=
  s.property.trans (u.lower s)

end Andreev.Bit

#print axioms Andreev.Bit.programCount_lower
#print axioms Andreev.Bit.universalGap_pos
#print axioms Andreev.Bit.universalGap_le
#print axioms Andreev.Bit.universalSize_ge
