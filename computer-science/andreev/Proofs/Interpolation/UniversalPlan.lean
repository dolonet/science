import NetReturn
import NetSource
import NetPad

namespace Andreev.Bit

variable {s d : ℕ}

def netRule (big : 2*s < 2^d) : ∀ a : NetVertex s d, NetRule s d (netKey s d a)
  | .inl a => netReturn s a
  | .inr (.inl a) => netSource s a
  | .inr (.inr i) => netPad big i

def netPlan (big : 2*s < 2^d) :
    GatePlan (Fin 6) (programSize s d + s) (NetVertex s d) :=
  makePlan _ (netRule big) (.inr (.inr (Fin.last s)))

theorem net_route (big : 2*s < 2^d) (σ : Setting s d) (x : Fin s → Bool)
    (z : NetVertex s d → Bool) (hz : (netPlan big).Valid (Fin.append σ x) z)
    (h : ℕ) (ht : h ≤ d) (v : ℕ) (vt : v < 2^(d-h)) (j : Fin (portWidth h)) :
    netR z (atLane ht vt j) =
      (decodeProgram σ).graph.route h v (fun i => netS z (atLane ht vt i)) j := by
  induction h generalizing v with
  | zero =>
    rw [PortNetwork.route]
    exact (hz (.inl (atLane ht vt j))).trans (netReturn_leaf σ x z ht vt j)
  | succ h ih =>
    have child (b : Bool) :
        (fun i => netS z (atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt b) i)) =
          (decodeProgram σ).graph.toChild h v (fun i => netS z (atLane ht vt i)) b := by
      funext i
      exact (hz (.inr (.inl _))).trans (netSource_below σ x z ht vt b i)
    refine (hz (.inl (atLane ht vt j))).trans ((netReturn_node σ x z ht vt j).trans ?_)
    rw [PortNetwork.route]
    have up (b : Bool) (i : Fin (portWidth h)) :
        (decodeProgram σ).graph.up h v b i = false := rfl
    simp only [ih _ _ (portPath_valid ht vt _),child,up,Bool.xor_false]

theorem netPlan_correct (big : 2*s < 2^d) (σ : Setting s d) (x : Fin s → Bool) :
    (netPlan big).accepted (Fin.append σ x) ↔ (decodeProgram σ).accepts big x := by
  obtain ⟨z,hz⟩ := (netPlan big).valid_exists 0 (Fin.append σ x)
  let S := fun j => netS z (Lane.root j)
  have read : (decodeProgram σ).read x = x := by
    funext a
    simp [RootProgram.read,decodeProgram]
  have ret : (fun i => netR z (Lane.root i)) = (decodeProgram σ).graph.route d 0 S :=
    funext fun i => net_route big σ x z hz d le_rfl 0 (by simp) i
  have sol : RootEq ((decodeProgram σ).read x) (decodeProgram σ).op
      (decodeProgram σ).graph S := by
    intro j
    rw [read,← ret]
    exact (hz (.inr (.inl (Lane.root j)))).trans (netSource_top σ x z j)
  rw [RootProgram.accepts_iff _ _ _ _ sol,
    ← netPad_iff big σ x z (fun a => hz (.inr (.inr a)))]
  exact ⟨by
    rintro ⟨w,hw,bit⟩
    rw [(netPlan big).valid_unique hw hz] at bit
    exact bit, fun bit => ⟨z,hz,bit⟩⟩

#print axioms netRule
#print axioms netPlan
#print axioms net_route
#print axioms netPlan_correct

end Andreev.Bit
