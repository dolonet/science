import NetworkLane

namespace Andreev.Bit

/-- The first power of two strictly greater than twice the size. -/
def networkDepth (s : ℕ) := Nat.log 2 s + 2

theorem network_big (s : ℕ) : 2*s < 2^networkDepth s := by
  have pos := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
  rw [networkDepth, pow_succ]
  omega

theorem network_small {s : ℕ} (hs : 2 ≤ s) : 2^networkDepth s ≤ 4*s := by
  have le := Nat.pow_log_le_self 2 (show s ≠ 0 by omega)
  rw [networkDepth, pow_add]
  omega

theorem lane_bound {s : ℕ} (hs : 2 ≤ s) :
    laneSize (networkDepth s) ≤ 48 * (s * (Nat.log 2 s + 1)) := by
  have le : portWidth (networkDepth s) ≤ 16*s := by
    unfold portWidth
    have := network_small hs
    omega
  calc
    _ ≤ (3*(Nat.log 2 s + 1)) * (16*s) :=
      Nat.mul_le_mul (by unfold networkDepth; omega) le
    _ = _ := by ring

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s d : I → ℕ}

theorem WordTime.networkDepthTime (size : WordTime x (fun i => marks (s i)))
    (hs : ∀ i, 2 ≤ s i) : WordTime x (fun i => marks (networkDepth (s i))) :=
  (size.logTwo hs).add (WordTime.fixed x (marks 2))

theorem WordTime.networkWidth (size : WordTime x (fun i => marks (s i)))
    (hs : ∀ i, 2 ≤ s i) :
    WordTime x (fun i => marks (portWidth (networkDepth (s i)))) := by
  obtain ⟨p,hp⟩ := ((WordTime.fixed x (marks 4)).mul size).size
  refine (WordTime.fixed x (marks 4)).mul
    (WordTime.powBounded p (WordTime.fixed x (marks 2)) (size.networkDepthTime hs)
      (fun _ => by decide) ?_)
  intro i
  exact (network_small (hs i)).trans (by simpa only [marks_length] using hp i)

theorem WordTime.laneSizeTime (depth : WordTime x (fun i => marks (d i)))
    (width : WordTime x (fun i => marks (portWidth (d i)))) :
    WordTime x (fun i => marks (laneSize (d i))) :=
  (depth.add (WordTime.fixed x (marks 1))).mul width

#print axioms network_big
#print axioms network_small
#print axioms lane_bound
#print axioms WordTime.networkDepthTime
#print axioms WordTime.networkWidth
#print axioms WordTime.laneSizeTime

end Andreev.Bit
