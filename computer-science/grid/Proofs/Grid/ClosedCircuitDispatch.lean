import Grid.ClosedCircuitFinalExec
import Grid.ClosedCircuitGateRefs

/-! The physically tested gate address selects exactly one of the
constant, tableau, or final-disjunction cases. -/
namespace Grid.Closed.Circuit
open Code Macro Register TimeCircuit Complexity.CookTableau Complexity.Guard Complexity.Stream
open Graph (Slot sendRows sendCount)

def selectedGate {q a r : ℕ} {M : Complexity.CookTableau.Machine q a r}
    (D : Deterministic M) (enc : Bool → Fin a) (emit polarity : Bool) (v : Values 96) : Graph.Program :=
  if v 17 = 0 then gate emit polarity 0 else
    if v 17 = v 15 then gate emit polarity 1 else
      if v 17 < v 9 then Circuit.bodyGate D enc emit polarity else Circuit.finalGate M emit polarity

private theorem compare_gate_saved {v u : Values 96} (h : Except v u compareTouched) : keepGate v u :=
  fun i hi => h i ((by decide : ∀ i : Slot, i ∈ gateSaved → i ∉ compareTouched) i hi)

private theorem compare_gate_count {v u : Values 96} (h : Except v u compareTouched) : u 50 = v 50 :=
  h 50 (by decide)

theorem switch_gate_eval {q a r m : ℕ} {M : Complexity.CookTableau.Machine q a r}
    (D : Deterministic M) (enc : Bool → Fin a) (x : List Bool) (w k : ℕ)
    (hw : 0 < w) (v : Values 96) (hv : Fits v w) (h40 : v 40 < 2) (h92 : v 92 < 2)
    (emit polarity : Bool) (i : Fin m) (g : Gate m)
    (action : ∀ u, Fits u w → keepGate v u → u 50 = v 50 → u 40 < 2 → u 92 < 2 →
      GateAnswer (selectedGate D enc emit polarity v) x w k u emit polarity i g) :
    GateAnswer (atGate D enc emit polarity) x w k v emit polarity i g := by
  let gate0 := gate emit polarity 0
  let gate1 := gate emit polarity 1
  let bCode := Circuit.bodyGate D enc emit polarity
  let fCode := Circuit.finalGate M emit polarity
  let after0 := Graph.testEq 40 17 15 ≫ₛ ifPred 40 gate1 (Macro.lt 40 17 9 93 94 ≫ₛ ifPred 40 bCode fCode)
  change GateAnswer (ifZero 17 gate0 after0) x w k v emit polarity i g
  by_cases h0 : v 17 = 0
  · obtain ⟨z,hz,hzK,hz40,hz92,hz50,hzE⟩ := action v hv (fun _ _ => rfl) rfl h40 h92
    exact ⟨z,hz,hzK,hz40,hz92,hz50,ifZero_changes (.start x) w v hv 17 gate0 after0
      (by simpa only [selectedGate,h0,if_true] using hzE)⟩
  · obtain ⟨u,hu,hu40,huK,huE⟩ := test_equal x w hw v hv h40 (a:=17) (b:=15)
      (by unfold cmpSafe; decide) (by unfold cmpSafe; decide)
    have huG := compare_gate_saved huK
    have hu50 := compare_gate_count huK
    have huF : u 40 < 2 := hu40.symm ▸ flag_lt_two _
    have hu92 : u 92 < 2 := (huK 92 (by decide)).symm ▸ h92
    suffices H : GateAnswer (ifPred 40 gate1 (Macro.lt 40 17 9 93 94 ≫ₛ ifPred 40 bCode fCode))
        x w k u emit polarity i g by
      obtain ⟨z,hz,hzK,hz40,hz92,hz50,hzE⟩ := H.prepend huE huG hu50
      exact ⟨z,hz,hzK,hz40,hz92,hz50,ifZero_changes (.start x) w v hv 17 gate0 after0
        (by simpa only [h0,if_false] using hzE)⟩
    by_cases h1 : v 17 = v 15
    · have h01 : v 15 ≠ 0 := by rwa [← h1]
      obtain ⟨z,hz,hzK,hz40,hz92,hz50,hzE⟩ := action u hu huG hu50 huF hu92
      exact ⟨z,hz,hzK,hz40,hz92,hz50,branch_flag (.start x) w u hw 40 _ hu40
        gate1 (Macro.lt 40 17 9 93 94 ≫ₛ ifPred 40 bCode fCode)
        (by simpa only [selectedGate,h0,h1,h01,if_false,if_true,decide_True] using hzE)⟩
    · obtain ⟨t,ht,ht40,htK,htE⟩ := test_less x w hw u hu huF (a:=17) (b:=9)
        (by unfold cmpSafe; decide) (by unfold cmpSafe; decide)
      have htG := compare_gate_saved htK
      have ht50 := compare_gate_count htK
      have ht92 : t 92 < 2 := (htK 92 (by decide)).symm ▸ hu92
      have hTL : t 40 = (decide (v 17 < v 9)).toNat := by
        simpa only [huG 17 (by decide),huG 9 (by decide)] using ht40
      have hTF : t 40 < 2 := hTL.symm ▸ flag_lt_two _
      obtain ⟨z,hz,hzK,hz40,hz92,hz50,hzE⟩ :=
        action t ht (fun j hj => (htG j hj).trans (huG j hj)) (ht50.trans hu50) hTF ht92
      have hInner := branch_flag (.start x) w t hw 40 _ hTL bCode fCode (out:=_)
        (by simpa [selectedGate,h0,h1,bCode,fCode] using hzE)
      have hOuter := branch_flag (.start x) w u hw 40 _ hu40 gate1
        (Macro.lt 40 17 9 93 94 ≫ₛ ifPred 40 bCode fCode) (out:=_)
        (by simpa [h1] using htE.seq hInner)
      exact ⟨z,hz,fun j hj => (hzK j hj).trans (htG j hj),hz40,hz92,by simpa only [ht50] using hz50,hOuter⟩

/-- Only the local update cases are needed by the complete dispatcher. -/
def BodyGateExecution {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (x : List Bool) (polarity : Bool) : Prop :=
  let w := physicalWidth P x.length
  let S := alphabetSize q a
  let T := time P.coefficient P.degree x.length
  let B := band (x.map P.encode).length T
  let C := P.deterministic.bandModel (x.map P.encode) T
  ∀ (emit : Bool) (k : ℕ) (v : Values 96) (t : Fin (T+1)) (p : Fin B) (a : Fin S) (s : Fin (slots S)),
    let i := bodyId t p a s
    let g := TimeCircuit.bodyGate C t p a s
    Fits v w → sourceInvariant P x v → v 17 = i.val → v 40 < 2 → v 92 < 2 →
    (emit = true → k ≤ w ∧ sourceGateCount P x+3 ≤ 2^w ∧ 4 ≤ 2^w ∧ v 56 = 2^k-1) →
    v 50+sendCount emit [gateRecord polarity i g] < 2^w →
    GateAnswer (Circuit.bodyGate P.deterministic P.encode emit polarity) x w k v emit polarity i g

theorem dispatch_gate_eval {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (x : List Bool) (polarity : Bool)
    (hBody : BodyGateExecution P x polarity) : LocalGateExecution P x polarity := by
  let S := alphabetSize q a
  let w := physicalWidth P x.length
  let T := time P.coefficient P.degree x.length
  let B := band (x.map P.encode).length T
  let C := P.deterministic.bandModel (x.map P.encode) T
  let m := sourceGateCount P x
  intro emit k v i hv hR hi h40 h92 hE hCount
  let g := (sourceCircuit P x).gate i
  have hw : 0 < w := (wire_ranges P x polarity).1
  have hm : v 10 = m := by rw [hR.gates]; simp only [m,sourceGateCount,List.length_map]
  have hB : cells P.coefficient P.degree x.length = B := by simp only [B,List.length_map,T,cells]
  have hStart : v 9 = bodySize S B T+2 := by rw [hR.finals,hR.body,hB]
  apply switch_gate_eval P.deterministic P.encode x w k hw v hv h40 h92 emit polarity i g
  intro u hu hK h50 hu40 hu92
  have hU := (source_layout P x).fixed v u hR (fun j hj => hK j (List.mem_append.mpr (Or.inl hj)))
  have hu17 := (hK 17 (by decide)).trans hi
  have huE (e : emit = true) : k ≤ w ∧ m+3 ≤ 2^w ∧ 4 ≤ 2^w ∧ u 56 = 2^k-1 := by
    obtain ⟨a,b,c,d⟩ := hE e
    exact ⟨a,b,c,(hK 56 (by decide)).trans d⟩
  change v 50+sendCount emit [gateRecord polarity i g] < 2^w at hCount
  have huC : u 50+sendCount emit [gateRecord polarity i g] < 2^w := by rwa [h50]
  have hx : sourceCircuit P x = C.circuit T := rfl
  rcases (addrIndex S B T).surjective i with ⟨address,rfl⟩
  rcases address with b | ⟨t,p,a,s⟩ | j
  · have hg : g = .const b := by simp [g,hx,nodeGate]
    rw [hg] at huC ⊢
    obtain H := gate_emit_eval x w k u hu emit polarity (constId (S:=S) (B:=B) (T:=T) b)
      (.const b) ((hK 10 (by decide)).trans hm) hu17 hU.zero trivial hu40 hu92 huE huC
    cases b
    · have h0 : v 17 = 0 := hi
      simpa only [selectedGate,h0,if_true,kind] using H
    · have h1 : v 17 = 1 := hi
      simpa only [selectedGate,h1,hR.one,show (1:ℕ) ≠ 0 by decide,if_false,if_true,kind] using H
  · have hg : g = TimeCircuit.bodyGate C t p a s := by simp [g,hx,nodeGate]
    have hLt : v 17 < v 9 := by
      have H := body_before_out (t,p,a,s) (0 : Fin (B*S+1))
      change (bodyId t p a s).val < (outId (T:=T) (0 : Fin (B*S+1))).val at H
      rwa [hi,hStart,outId_value,Nat.add_zero] at *
    have hGt : 1 < v 17 := by
      have H := const_before_body true (t,p,a,s)
      exact hi.symm ▸ H
    have hN0 : v 17 ≠ 0 := by omega
    have hN1 : v 17 ≠ v 15 := by rw [hR.one]; omega
    rw [hg] at huC ⊢
    have H := hBody emit k u t p a s hu hU hu17 hu40 hu92 huE huC
    simpa only [selectedGate,hN0,hN1,hLt,if_false,if_true] using H
  · have hg : g = TimeCircuit.finalGate C T j := by simp [g,hx,nodeGate]
    have hGe : ¬ v 17 < v 9 := by
      rw [hi,hStart]
      change ¬ (outId (T:=T) j).val < bodySize S B T+2
      rw [outId_value]
      omega
    have hGt : 1 < v 17 := by
      have H := const_before_out (T:=T) true j
      exact hi.symm ▸ H
    have hN0 : v 17 ≠ 0 := by omega
    have hN1 : v 17 ≠ v 15 := by rw [hR.one]; omega
    rw [hg] at huC ⊢
    have H := final_gate_eval P x emit polarity k u j hu hU hu17 hu40 hu92 huE huC
    simpa only [selectedGate,hN0,hN1,hGe,if_false] using H

theorem wire_gate_cases_from_body {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (x : List Bool) (polarity : Bool)
    (hBody : BodyGateExecution P x polarity) : WireGateCases P x polarity :=
  wire_gate_cases_of_local P x polarity (dispatch_gate_eval P x polarity hBody)

end Grid.Closed.Circuit
