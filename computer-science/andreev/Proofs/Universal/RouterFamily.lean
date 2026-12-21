import RouterPlanTime
import NetSize

namespace Andreev.Bit.Compact

open Andreev.Network Andreev.Unroll DG285.Grid

theorem routerTap_bound {s : ℕ} (hs : 2 ≤ s) :
    (tapNumber s (networkDepth s)).size ≤ 140 * (s * (Nat.log 2 s + 1)) := by
  have large : s ≤ s * (Nat.log 2 s+1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [tap_count]
  calc
    _ ≤ (14*networkDepth s+5)*(4*s)+4*(s+1)+2*s := by
      exact Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (network_small hs)) _) _
    _ = 56*(s*(Nat.log 2 s+1))+82*s+4 := by unfold networkDepth; ring
    _ ≤ 140*(s*(Nat.log 2 s+1)) := by omega

def routerCost (g s : ℕ) :=
  total (routerInputs s (networkDepth s)) g ((netNumber s (networkDepth s)).size+1)

theorem routerCost_upper {s : ℕ} (hs : 2 ≤ s) (g : ℕ) :
    routerCost g s ≤ (142 + 98*g) * (s * (Nat.log 2 s + 1)) := by
  have pos : s ≤ s * (Nat.log 2 s + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have size := routerTap_bound hs
  have lanes := lane_bound hs
  have nodes : (netNumber s (networkDepth s)).size+1 ≤ 98 * (s * (Nat.log 2 s + 1)) := by
    change laneSize (networkDepth s) + (laneSize (networkDepth s) + (s+1)) + 1 ≤ _
    omega
  have cost := Nat.mul_le_mul_left g nodes
  rw [← Nat.mul_assoc, Nat.mul_comm g 98] at cost
  rw [Nat.add_mul]
  unfold routerCost total routerInputs
  omega

/-- A single uniformly generated Boolean circuit for every compact setting
and data input, including arbitrary masks and settings outside the compiler image. -/
theorem router_circuit :
    ∃ G : ℕ, ∃ gates : CircuitSize → ℕ,
    ∃ c : ∀ s : CircuitSize, RawCircuit (routerInputs s.val (networkDepth s.val)) (gates s),
      (∀ s, gates s ≤ G * (s.val * (Nat.log 2 s.val + 1))) ∧
        WordTime sizeWord (fun s => circuitWord (c s)) ∧
          ∀ (s : CircuitSize) (σ : RouterSetting s.val (networkDepth s.val)) (x : Fin s.val → Bool),
            (c s).accepted (Fin.append σ x) ↔ accepts (network_big s.val) (routerProgram σ) x := by
  have sz : WordTime sizeWord (fun s => marks s.val) := WordTime.self _
  have lay := sz.layout (fun s => s.property)
  obtain ⟨g,_,make⟩ := plan_circuits_size (Fin 7) 0
  obtain ⟨c,time,ok⟩ := make (routerPlanTime lay (fun s => network_big s.val))
  exact ⟨142+98*g,fun s => routerCost g s.val,c,fun s => routerCost_upper s.property g,time,
    fun s σ x => (ok s _).trans (routerPlan_correct (network_big s.val) σ x)⟩

#print axioms routerTap_bound
#print axioms routerCost_upper
#print axioms router_circuit

end Andreev.Bit.Compact
