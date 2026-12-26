import Grid.ClosedCircuitGateBodyAnd
import Grid.ClosedCircuitGateSymbol

/-! Read back the flag-one branch of each triple. The local transition
lookup determines whether the gate is a conjunction or false. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit Complexity.CookTableau Complexity.Guard
open Graph (Slot)
variable {q a r T w k n : ℕ} {M : Complexity.CookTableau.Machine q a r}
variable {emit polarity : Bool}

abbrev S (q a : ℕ) := alphabetSize q a

theorem middle_gate (D : Deterministic M) (x : List Bool)
    (C : LocalModel (S q a) (band n T)) (t : Fin (T+1)) (p : Fin (band n T))
    (s : Fin (S q a)) (j : Triple q a) (left center right : Fin (S q a))
    (hLocal : nextSymbol D j = C.update left center right) (hRight : C.right p = movedPosition n T p .right)
    (v : Values 96) (hw : 0 < w) (hm : gateCount (S q a) (band n T) T < 2^w)
    (hS : S q a < 2^w) (hT : triples (S q a) < 2^w) (H : ReferenceBank (S q a) (band n T) T t v)
    (hp : v 26 = p.val) (hs : v 27 = s.val) (hj : v 29 = j.val) (hf : v 30 = 1)
    (h15 : v 15 = 1) (hr : v 33 = right.val) (hB : v 3 = band n T) (other : Graph.Program) :
    let i := bodyId t p s (branchSlot j 1)
    let good := Gate.both (bodyId t p s (branchSlot j 0)) (C.readId (previousTime t) (C.right p) right)
    let G := if C.update left center right = s then good else Gate.const false
    GateInput emit polarity k w i G v →
      GateOutput x emit polarity k w i G v (Graph.testEq 40 30 15 ≫ₛ ifPred 40
        (transitionSymbol D ≫ₛ Graph.testEq 40 37 27 ≫ₛ ifPred 40
          (Graph.cp 18 17 ≫ₛ Graph.dec 18 ≫ₛ rightRef 19 33 C.blank.val ≫ₛ gate emit polarity 2)
          (gate emit polarity 0)) other) := by
  intro i good G A
  obtain ⟨u,hu,huV,huK,huE⟩ := test_equal x w hw v A.fits A.flag40 (a:=30) (b:=15)
    (by unfold cmpSafe; decide) (by unfold cmpSafe; decide)
  have keepU := kept.ofExcept huK (by decide : ∀ j ∈ liveSlots, j ∉ compareTouched)
  have hu40 : u 40 = true.toNat := by simpa [hf,h15] using huV
  have huF : u 40 < 2 := hu40.symm ▸ flag_lt_two true
  have huI := A.carry hu keepU huF ((huK 92 (by decide)).symm ▸ A.flag92)
  apply GateOutput.prepend huE keepU
  apply GateOutput.bit_branch hw 40 true hu40
  simp only [if_pos rfl]
  obtain ⟨u1,ha,haF,ha37,haK,haE⟩ := transition_eval D x w hw hT hS j u hu huF ((huK 29 (by decide)).trans hj)
  have keepA := kept.ofExcept haK (by decide : ∀ j ∈ liveSlots, j ∉ symbolTouched)
  apply GateOutput.prepend haE keepA
  have haI := huI.carry ha keepA haF ((haK 92 (by decide)).symm ▸ huI.flag92)
  obtain ⟨z,hz,hzV,hzK,hzE⟩ := test_equal x w hw u1 ha haF (a:=37) (b:=27)
    (by unfold cmpSafe; decide) (by unfold cmpSafe; decide)
  have keepZ := kept.ofExcept hzK (by decide : ∀ j ∈ liveSlots, j ∉ compareTouched)
  apply GateOutput.prepend hzE keepZ
  let b := decide (C.update left center right = s)
  have hzFlag : z 40 = b.toNat := by
    rw [ha37,hLocal,haK 27 (by decide),huK 27 (by decide),hs] at hzV
    refine hzV.trans (congrArg Bool.toNat ?_)
    rw [Bool.eq_iff_iff]
    simp [b,Fin.ext_iff]
  have hzI := haI.carry hz keepZ (hzFlag.symm ▸ flag_lt_two b) ((hzK 92 (by decide)).symm ▸ haI.flag92)
  apply GateOutput.bit_branch hw 40 b hzFlag
  by_cases h : C.update left center right = s
  · have K₀ := (huK.then haK).then hzK
    let L : List Slot := (compareTouched++symbolTouched)++compareTouched
    have Hkeep (a : Slot) (ha : a ∉ L) : z a = v a := K₀ a ha
    have Href : ReferenceBank (S q a) (band n T) T t z :=
      ⟨(Hkeep 25 (by decide)).trans H.step,(Hkeep 7 (by decide)).trans H.layer,
        (Hkeep 6 (by decide)).trans H.point,(Hkeep 5 (by decide)).trans H.slots⟩
    have I : GateInput emit polarity k w i good z := by simpa [G,h] using hzI
    have K := gate_and_one x C t p s j right hRight z hw hm (C.blank.isLt.trans hS) Href
      ((Hkeep 26 (by decide)).trans hp) ((Hkeep 33 (by decide)).trans hr) ((Hkeep 3 (by decide)).trans hB) I
    simpa [G,b,h,i,good] using K
  · have I : GateInput emit polarity k w i (.const false) z := by simpa [G,h] using hzI
    simpa [G,b,h,kind] using I.issue (x:=x) trivial

end Grid.Closed.Circuit
