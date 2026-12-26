import Grid.ClosedCircuitFinalChoice
import Grid.ClosedCircuitWireGates

/-! The output disjunction is generated in ascending order. Its first
gate is false. Each later gate joins the preceding term to a last-layer
accepting cell, or to the fixed false constant. -/
namespace Grid.Closed.Circuit
open Code Macro Register TimeCircuit Complexity.CookTableau Complexity.Guard Complexity.Stream
open Graph (Slot sendRows sendCount)

def GateAnswer {m : ℕ} (p : Graph.Program) (x : List Bool) (w k : ℕ)
    (v : Values 96) (emit polarity : Bool) (i : Fin m) (g : Gate m) : Prop :=
  ∃ z, Fits z w ∧ keepGate v z ∧ z 40 < 2 ∧ z 92 < 2 ∧
    z 50 = v 50+sendCount emit [gateRecord polarity i g] ∧
    Changes p (.start x) w v (sendRows emit k (m+3) [gateRecord polarity i g]) z

theorem GateAnswer.prepend {m : ℕ} {p q : Graph.Program} {x : List Bool} {w k : ℕ}
    {v u : Values 96} {emit polarity : Bool} {i : Fin m} {g : Gate m}
    (h : GateAnswer q x w k u emit polarity i g) (hp : Changes p (.start x) w v [] u)
    (hK : keepGate v u) (h50 : u 50 = v 50) : GateAnswer (p ≫ₛ q) x w k v emit polarity i g := by
  obtain ⟨z,hz,hzK,hz40,hz92,hz50,hzE⟩ := h
  exact ⟨z,hz,fun j hj => (hzK j hj).trans (hK j hj),hz40,hz92,hz50.trans (congrArg (·+_) h50),
    hp.seq hzE⟩

private theorem pair_decode {A S : ℕ} (i : Fin (A*S)) :
    let a := (finProdFinEquiv : Fin A × Fin S ≃ _).symm i
    i.val/S = a.1.val ∧ i.val%S = a.2.val := by
  exact ⟨rfl,rfl⟩

theorem final_gate_eval {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (x : List Bool)
    (emit polarity : Bool) (k : ℕ) (v : Values 96)
    (j : Fin (band (x.map P.encode).length (time P.coefficient P.degree x.length)*alphabetSize q a+1)) :
    let w := physicalWidth P x.length
    let T := time P.coefficient P.degree x.length
    let i := outId (T:=T) j
    let C := P.deterministic.bandModel (x.map P.encode) T
    let g := TimeCircuit.finalGate C T j
    Fits v w → sourceInvariant P x v → v 17 = i.val → v 40 < 2 → v 92 < 2 →
    (emit = true → k ≤ w ∧ sourceGateCount P x+3 ≤ 2^w ∧ 4 ≤ 2^w ∧ v 56 = 2^k-1) →
    v 50+sendCount emit [gateRecord polarity i g] < 2^w →
    GateAnswer (Circuit.finalGate P.machine emit polarity) x w k v emit polarity i g := by
  let w := physicalWidth P x.length
  let T := time P.coefficient P.degree x.length
  let S := alphabetSize q a
  let B := band (x.map P.encode).length T
  let m := sourceGateCount P x
  let C := P.deterministic.bandModel (x.map P.encode) T
  let i := outId (T:=T) j
  let g := TimeCircuit.finalGate C T j
  change Fits v w → sourceInvariant P x v → v 17 = i.val → v 40 < 2 → v 92 < 2 →
    (emit = true → k ≤ w ∧ m+3 ≤ 2^w ∧ 4 ≤ 2^w ∧ v 56 = 2^k-1) →
    v 50+sendCount emit [gateRecord polarity i g] < 2^w →
    GateAnswer (Circuit.finalGate P.machine emit polarity) x w k v emit polarity i g
  intro hv hR hi h40 h92 hEmit hCount
  have hw : 0 < w := (wire_ranges P x polarity).1
  have hB : cells P.coefficient P.degree x.length = B := by simp only [B,List.length_map,T,cells]
  have hBody : v 9 = bodySize S B T+2 := by rw [hR.finals,hR.body,hB]
  have hm : v 10 = m := by rw [hR.gates]; simp only [m,sourceGateCount,List.length_map]
  obtain ⟨u,hu,hu92,hu44,huK,huE⟩ := outputOffset_eval x w hw v hv h92
  have huIndex : u 44 = j.val := by
    rw [hu44,hi,outId_value,hBody]
    change bodySize S B T+2+j.val-(bodySize S B T+2) = j.val
    omega
  have huG : keepGate v u := by
    intro l hl
    exact huK _ ((by decide : ∀ l : Slot, l ∈ gateSaved → l ∉ [44]++scratch) l hl)
  have hu40 : u 40 < 2 := (huK 40 (by decide)).symm ▸ h40
  have hu50 : u 50 = v 50 := huK 50 (by decide)
  have huEmit (e : emit = true) : k ≤ w ∧ m+3 ≤ 2^w ∧ 4 ≤ 2^w ∧ u 56 = 2^k-1 := by
    obtain ⟨a,b,c,d⟩ := hEmit e
    exact ⟨a,b,c,(huG 56 (by decide)).trans d⟩
  let later := Graph.dec 44 ≫ₛ Graph.div 26 27 44 4 ≫ₛ Graph.cp 18 17 ≫ₛ Graph.dec 18 ≫ₛ
    erase 19 ≫ₛ finalChoiceScan P.machine (List.finRange S) ≫ₛ gate emit polarity 3
  suffices H : GateAnswer (ifZero 44 (gate emit polarity 0) later) x w k u emit polarity i g by
    obtain ⟨z,hz,hzK,hz40,hz92,hz50,hzE⟩ := H
    obtain ⟨t,htE,huE'⟩ := huE.seq_empty
    exact ⟨z,hz,fun l hl => (hzK l hl).trans (huG l hl),hz40,hz92,by simpa only [hu50] using hz50,
      htE.seq (huE'.seq hzE)⟩
  by_cases hj : j.val = 0
  · have hg : g = .const false := by simp [g,TimeCircuit.finalGate,hj]
    have hC : u 50+sendCount emit [gateRecord polarity i (.const false)] < 2^w := by rwa [hg,← hu50] at hCount
    obtain ⟨z,hz,hzK,hz40,hz92,hz50,hzE⟩ := gate_emit_eval x w k u hu emit polarity i (.const false)
      ((huG 10 (by decide)).trans hm) ((huG 17 (by decide)).trans hi)
      ((huG 14 (by decide)).trans hR.zero) trivial hu40 hu92 huEmit hC
    rw [hg]
    exact ⟨z,hz,hzK,hz40,hz92,hz50,ifZero_changes (.start x) w u hu 44 _ later
      (by simpa only [huIndex,hj,if_true] using hzE)⟩
  · let previous : Fin (B*S) := ⟨j.val-1,by have H : j.val < B*S+1 := j.isLt; omega⟩
    let pa := (finProdFinEquiv : Fin B × Fin S ≃ _).symm previous
    let old := outId (T:=T) ⟨previous.val,previous.isLt.trans (Nat.lt_succ_self _)⟩
    let addr := bodyId (Fin.last T) pa.1 pa.2 (lastSlot S)
    let other := if accepted P.machine pa.2 then addr else constId false
    have hg : g = .either old other := by
      have ha : accepted P.machine pa.2 = C.accepting pa.2 := by
        simp only [accepted,C,Deterministic.bandModel]
        exact Bool.beq_eq_decide_eq _ _
      simp only [g,TimeCircuit.finalGate,dif_neg hj,old,other,ha,pa,previous,addr]
    obtain ⟨t,ht,ht92,ht26,ht27,ht18,ht19,htK,htE⟩ := finalDecode_eval x w hw u hu hu92
    have htG : keepGate u t := by
      intro l hl
      exact htK _ ((by decide : ∀ l : Slot, l ∈ gateSaved → l ∉ [44,26,27,18,19]++scratch) l hl)
    have ht40 : t 40 < 2 := (htK 40 (by decide)).symm ▸ hu40
    have ht50 : t 50 = u 50 := htK 50 (by decide)
    have htF (e : emit = true) : k ≤ w ∧ m+3 ≤ 2^w ∧ 4 ≤ 2^w ∧ t 56 = 2^k-1 := by
      obtain ⟨a,b,c,d⟩ := huEmit e
      exact ⟨a,b,c,(htG 56 (by decide)).trans d⟩
    have ht4 : t 4 = S := (htG 4 (by decide)).trans ((huG 4 (by decide)).trans hR.symbols)
    have hu4 : u 4 = S := (huG 4 (by decide)).trans hR.symbols
    have htP : t 26 = pa.1.val := by rw [ht26,huIndex,hu4]; exact (pair_decode previous).1
    have htA : t 27 = pa.2.val := by rw [ht27,huIndex,hu4]; exact (pair_decode previous).2
    have htOld : t 18 = old.val := by
      rw [ht18,huG 17 (by decide),hi,outId_value,outId_value]
      change bodySize S B T+2+j.val-1 = bodySize S B T+2+(j.val-1)
      omega
    have htAddr : finalNumber t = addr.val := by
      have hR' (l) (hl : l ∈ gateSaved) : t l = v l := (htG l hl).trans (huG l hl)
      rw [finalNumber,hR' 2 (by decide),hR' 7 (by decide),hR' 6 (by decide),
        hR' 5 (by decide),htP,htA,hR.clock,hR.layer,hR.stride,hR.slotCount,hB,bodyId_value]
      change _ + (slots S-1) + 2 = _ + (lastSlot S).val + 2
      have hh : slots S-1 = (lastSlot S).val := by simp [slots,lastSlot]
      rw [hh]
      rfl
    have hmCap : gateCount S B T < 2^w := by
      change m < 2^w
      rw [← hm]
      exact hv 10
    have htCap : finalNumber t < 2^w := by rw [htAddr]; exact addr.isLt.trans hmCap
    have hSCap : alphabetSize q a < 2^w := by change S < 2^w; rw [← ht4]; exact ht 4
    obtain ⟨s,hs,hs40,hs92,hs19,hsK,hsE⟩ := final_choice_scan_eval P.machine x w hw hSCap
      pa.2 (List.finRange S) t ht ht40 ht92 htA htCap
    have hsG : keepGate t s := by
      intro l hl
      exact hsK _ ((by decide : ∀ l : Slot, l ∈ gateSaved → l ∉ finalChoiceTouched) l hl)
    have hs50 : s 50 = t 50 := hsK 50 (by decide)
    have hsF (e : emit = true) : k ≤ w ∧ m+3 ≤ 2^w ∧ 4 ≤ 2^w ∧ s 56 = 2^k-1 := by
      obtain ⟨a,b,c,d⟩ := htF e
      exact ⟨a,b,c,(hsG 56 (by decide)).trans d⟩
    have hPair : pair (.either old other) s := by
      refine ⟨(hsK 18 (by decide)).trans htOld,?_⟩
      change s 19 = other.val
      have hPa : pa.2 ∈ List.finRange S := by simp
      rw [hs19,htAddr,ht19]
      cases he : accepted P.machine pa.2 <;> simp [hPa,he,other]; rfl
    have hsCount : s 50+sendCount emit [gateRecord polarity i (.either old other)] < 2^w := by
      rwa [hg,← hu50,← ht50,← hs50] at hCount
    have hStable (l) (hl : l ∈ gateSaved) : s l = v l :=
      (hsG l hl).trans ((htG l hl).trans (huG l hl))
    obtain ⟨z,hz,hzK,hz40,hz92,hz50,hzE⟩ := gate_emit_eval x w k s hs emit polarity i (.either old other)
      ((hStable 10 (by decide)).trans hm) ((hStable 17 (by decide)).trans hi)
      ((hStable 14 (by decide)).trans hR.zero) hPair hs40 hs92 hsF hsCount
    rw [hg]
    refine ⟨z,hz,fun l hl => (hzK l hl).trans ((hsG l hl).trans (htG l hl)),hz40,hz92,?_,?_⟩
    · simpa only [hs50,ht50] using hz50
    · exact ifZero_changes (.start x) w u hu 44 (gate emit polarity 0) later (by
        rw [huIndex,if_neg hj]
        obtain ⟨b,hb,hRest⟩ := htE.seq_empty
        obtain ⟨c,hc,hRest⟩ := hRest.seq_empty
        obtain ⟨d,hd,hRest⟩ := hRest.seq_empty
        obtain ⟨e,he,hRest⟩ := hRest.seq_empty
        exact hb.seq (hc.seq (hd.seq (he.seq (hRest.seq (hsE.seq hzE))))))

end Grid.Closed.Circuit
