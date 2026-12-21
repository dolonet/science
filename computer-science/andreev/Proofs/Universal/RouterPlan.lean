import RouterReturn
import RouterSource

namespace Andreev.Bit.Compact

variable {s d : ℕ}

def routerPadTable (b : Fin 7 → Bool) : Bool :=
  b 0 && (!(b 1) || !(xor (b 2) (b 3)))

def routerPad (big : 2*s < 2^d) (a : Fin (s+1)) :
    RouterRule s d (lastSignal d + 1 + a.val) :=
  Fin.cases
    { wire := fun _ => routerSrc (Lane.root (rootOutput big))
      table := fun t => t 0
      earlier := by
        intro _ w eq
        cases eq
        exact Nat.lt_succ_of_le
          (sourceKey_le_bound d d (rootOutput big).val le_rfl (rootOutput big).isLt) }
    (fun i =>
      { wire := ![routerAcc i.castSucc,routerCfg (routerDataTap i false),routerDatum i,
          routerCfg (routerDataTap i true),routerOff,routerOff,routerOff]
        table := routerPadTable
        earlier := by
          intro k w eq
          fin_cases k <;> cases eq
          exact Nat.lt_succ_self _ })
    a

theorem routerPad_iff (big : 2*s < 2^d)
    (σ : RouterSetting s d) (x : Fin s → Bool) (z : NetVertex s d → Bool)
    (eq : ∀ a, netA z a = (routerPad big a).run (Fin.append σ x) z) :
    let P := (panel (routerProgram σ)).program s
    netA z (Fin.last s) = true ↔ netS z (Lane.root (rootOutput big)) = true ∧
      ∀ a, P.pad a = true → P.read x a = false := by
  let p := routerProgram σ
  let P := (panel p).program s
  let test : Fin s → Bool := fun i => !(P.pad i) || !(P.read x i)
  have init : netA z 0 = netS z (Lane.root (rootOutput big)) := eq 0
  have step (i : Fin s) : netA z i.succ = (netA z i.castSucc && test i) := by
    rw [eq]
    change (planValue (Fin.append σ x) z (routerAcc i.castSucc) &&
      (!(planValue (Fin.append σ x) z (routerCfg (routerDataTap i false))) ||
       !(xor (planValue (Fin.append σ x) z (routerDatum i))
         (planValue (Fin.append σ x) z (routerCfg (routerDataTap i true)))))) = _
    simp only [routerAcc_value, routerCfg_value, routerDatum_value, test, P, p,
      routerDataTap, panel_pad big, RootProgram.read, panel_flip big]
  dsimp only
  rw [boolChain_iff (netA z) test _ init step]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  change test i = true ↔ P.pad i = true → P.read x i = false
  cases hpad : P.pad i <;> cases hread : P.read x i <;> simp [test,hpad,hread]

def routerRetRule (a : Lane d) : RouterRule s d (returnKey d a.h a.j) :=
  match a with
  | ⟨0, _, j, _, vt, jp⟩ => routerLeaf vt ⟨j,jp⟩
  | ⟨h+1, v, j, ht, vt, jp⟩ =>
    routerReturn ⟨h+1,v,j,ht,vt,jp⟩ (Nat.zero_lt_succ _)

def routerRule (big : 2*s < 2^d) : ∀ a : NetVertex s d, RouterRule s d (netKey s d a)
  | .inl a => routerRetRule a
  | .inr (.inl a) => routerSource a
  | .inr (.inr i) => routerPad big i

def routerPlan (big : 2*s < 2^d) :
    GatePlan (Fin 7) (routerInputs s d) (NetVertex s d) :=
  makePlan _ (routerRule big) (.inr (.inr (Fin.last s)))

theorem router_route (big : 2*s < 2^d) (σ : RouterSetting s d) (x : Fin s → Bool)
    (z : NetVertex s d → Bool) (hz : (routerPlan big).Valid (Fin.append σ x) z)
    (h : ℕ) (ht : h ≤ d) (v : ℕ) (vt : v < 2^(d-h)) (j : Fin (portWidth h)) :
    netR z (atLane ht vt j) =
      ((panel (routerProgram σ)).program s).graph.route h v (fun i => netS z (atLane ht vt i)) j := by
  induction h generalizing v with
  | zero =>
    exact (hz (.inl (atLane ht vt j))).trans (routerLeaf_run big σ x z vt j)
  | succ h ih =>
    let P := (panel (routerProgram σ)).program s
    have child (b : Bool) :
        (fun i => netS z (atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt b) i)) =
          P.graph.toChild h v (fun i => netS z (atLane ht vt i)) b := by
      funext i
      exact (hz (.inr (.inl _))).trans (routerSource_below big σ x z ht vt b i)
    refine (hz (.inl (atLane ht vt j))).trans ((routerReturn_run big σ x z ht vt j).trans ?_)
    rw [PortNetwork.route]
    simp only [ih _ _ (portPath_valid ht vt _), child]

theorem routerPlan_correct (big : 2*s < 2^d) (σ : RouterSetting s d) (x : Fin s → Bool) :
    (routerPlan big).accepted (Fin.append σ x) ↔ accepts big (routerProgram σ) x := by
  obtain ⟨z,hz⟩ := (routerPlan big).valid_exists 0 (Fin.append σ x)
  let S := fun j => netS z (Lane.root j)
  let P := (panel (routerProgram σ)).program s
  have ret : (fun i => netR z (Lane.root i)) = P.graph.route d 0 S :=
    funext fun i => router_route big σ x z hz d le_rfl 0 (by simp) i
  have sol : RootEq (P.read x) P.op P.graph S := by
    intro j
    rw [← ret]
    exact (hz (.inr (.inl (Lane.root j)))).trans (routerSource_top big σ x z j)
  change _ ↔ P.accepts big x
  have pad : netA z (Fin.last s) = true ↔ S (rootOutput big) = true ∧
      ∀ a, P.pad a = true → P.read x a = false :=
    routerPad_iff big σ x z (fun a => hz (.inr (.inr a)))
  rw [RootProgram.accepts_iff _ _ _ _ sol, ← pad]
  exact ⟨by
    rintro ⟨w,hw,bit⟩
    rw [(routerPlan big).valid_unique hw hz] at bit
    exact bit, fun bit => ⟨z,hz,bit⟩⟩

#print axioms routerPad_iff
#print axioms routerPlan
#print axioms router_route
#print axioms routerPlan_correct

end Andreev.Bit.Compact
