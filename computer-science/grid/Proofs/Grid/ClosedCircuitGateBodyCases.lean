import Grid.ClosedCircuitGateBodyStep
import Grid.ClosedCircuitGateAddress
import Grid.ClosedCircuitInitial

/-! The initial layer and local OR branch of a body gate. The latter
uses the two previous gate indices directly. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit Complexity.CookTableau Complexity.Guard
open Graph (Slot Assign)

abbrev InputBand {a : ℕ} (bits : List Bool) (enc : Bool → Fin a) (T : ℕ) :=
  band (bits.map enc).length T

variable {q a r T : ℕ} {M : Complexity.CookTableau.Machine q a r}
variable {x : List Bool} {enc : Bool → Fin a} {emit polarity : Bool} {k w : ℕ}

theorem initial_gate (D : Deterministic M)
    (t : Fin (T+1)) (p : Fin (InputBand x enc T)) (s : Fin (alphabetSize q a))
    (j : Fin (slots (alphabetSize q a))) (v : Values 96)
    (hw : 0 < w) (hS : alphabetSize q a ≤ 2^w) (hT : v 2 = T) (hp : v 26 = p.val) (hs : v 27 = s.val) :
    let b := decide ((D.bandModel (x.map enc) T).initial p = s)
    GateInput emit polarity k w (bodyId t p s j) (.const b) v →
      GateOutput x emit polarity k w (bodyId t p s j) (.const b) v
        (initialSymbol M enc ≫ₛ Graph.testEq 40 37 27 ≫ₛ ifPred 40 (gate emit polarity 1) (gate emit polarity 0)) := by
  intro b H
  obtain ⟨u,hu,hu37,huF,huK,huE⟩ := initialSymbol_eval M enc x w v H.fits hw H.flag40 hS _ _ hp hT
  let hvK := kept.ofExcept huK (by decide : ∀ j ∈ liveSlots, j ∉ initialTouched)
  have huI := H.carry hu hvK huF ((huK 92 (by decide)).symm ▸ H.flag92)
  apply GateOutput.prepend huE hvK
  obtain ⟨z,hz,hz40,hzK,hzE⟩ := test_equal x w hw u hu huF (a:=37) (b:=27)
    (by unfold cmpSafe; decide) (by unfold cmpSafe; decide)
  let huK' := kept.ofExcept hzK (by decide : ∀ j ∈ liveSlots, j ∉ compareTouched)
  have hF : z 40 = b.toNat := by
    rw [initialAt_band D enc x T p] at hu37
    rw [hu37,huK 27 (by decide),hs] at hz40
    refine hz40.trans (congrArg Bool.toNat ?_)
    rw [Bool.eq_iff_iff]
    simp [b,Fin.ext_iff]
  apply GateOutput.prepend hzE huK'
  have H' := huI.carry hz huK' (hF.symm ▸ flag_lt_two b) ((hzK 92 (by decide)).symm ▸ huI.flag92)
  apply GateOutput.bit_branch hw 40 b hF
  cases h : b with
  | false => simpa [h,kind] using H'.issue (x:=x) trivial
  | true => simpa [h,kind] using H'.issue (x:=x) trivial

def orWords : List GateWord :=
  [.arithmetic (.copy 18 17),.arithmetic (.down 18),.arithmetic (.down 18),.arithmetic (.down 18),
    .arithmetic (.copy 19 17),.arithmetic (.down 19)]

def orPrepare : Graph.Program := GateWord.codes orWords

theorem prepare_or (x : List Bool) (w : ℕ) (hw : 0 < w) (v : Values 96)
    (hv : Fits v w) (hf : v 92 < 2) :
    ∃ z, Fits z w ∧ kept v z ∧ z 40 = v 40 ∧ z 92 < 2 ∧
      z 18 = v 17-3 ∧ z 19 = v 17-1 ∧ Changes orPrepare (.start x) w v [] z := by
  have h : GateWord.fits w orWords v := by
    have H := hv 17
    simp [orWords,GateWord.fits,GateWord.legal,GateWord.distinct,GateWord.addresses,
      GateWord.bound,GateWord.model,Assign.model,Assign.target,Assign.value,Assign.addresses,Function.update,Nat.sub_sub]
    omega
  obtain ⟨z,hz,hzF,hzM,hzE⟩ := GateWord.execute (.start x) w hw orWords v v hv hf (fun _ _ => rfl) h
  have hK (a : Slot) (ha : a ∉ scratch) (hb : a ∉ [18,19]) : z a = v a :=
    (hzM a ha).trans (GateWord.models_keep _ _ _
      ((by decide : ∀ a : Slot, a ∉ [18,19] → a ∉ orWords.bind GateWord.targets) a hb))
  refine ⟨z,hz,fun a ha => hK a ((by decide : ∀ a ∈ liveSlots, a ∉ scratch) a ha)
    ((by decide : ∀ a ∈ liveSlots, a ∉ [18,19]) a ha),hK 40 (by decide) (by decide),hzF,?_,?_,hzE⟩
  · rw [hzM 18 (by decide)]
    simp [orWords,GateWord.models,GateWord.model,Assign.model,Assign.target,Assign.value,Function.update,Nat.sub_sub]
  · rw [hzM 19 (by decide)]
    simp [orWords,GateWord.models,GateWord.model,Assign.model,Assign.target,Assign.value,Function.update]

private theorem or_seq (x : List Bool) (w : ℕ) (v u z : Values 96) (p : Graph.Program)
    (out : List Bool) (h : Changes orPrepare (.start x) w v [] u) (hp : Changes p (.start x) w u out z) :
    Changes (Graph.cp 18 17 ≫ₛ Graph.dec 18 ≫ₛ Graph.dec 18 ≫ₛ Graph.dec 18 ≫ₛ
      Graph.cp 19 17 ≫ₛ Graph.dec 19 ≫ₛ p) (.start x) w v out z := by
  obtain ⟨a,h₁,h⟩ := h.seq_empty
  obtain ⟨b,h₂,h⟩ := h.seq_empty
  obtain ⟨c,h₃,h⟩ := h.seq_empty
  obtain ⟨d,h₄,h⟩ := h.seq_empty
  obtain ⟨e,h₅,h₆⟩ := h.seq_empty
  exact h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq (h₆.seq hp)))))

theorem or_gate {S B T : ℕ} (x : List Bool) (hw : 0 < w) (t : Fin (T+1)) (p : Fin B)
    (a : Fin S) (j : Fin (triples S)) (v : Values 96) :
    let i := bodyId t p a (branchSlot j 2)
    let g := Gate.either (bodyId t p a (prevSlot j)) (bodyId t p a (branchSlot j 1))
    GateInput emit polarity k w i g v →
      GateOutput x emit polarity k w i g v
        (Graph.cp 18 17 ≫ₛ Graph.dec 18 ≫ₛ Graph.dec 18 ≫ₛ Graph.dec 18 ≫ₛ
          Graph.cp 19 17 ≫ₛ Graph.dec 19 ≫ₛ gate emit polarity 3) := by
  intro i g H
  obtain ⟨u,hu,huK,hu40,hu92,hu18,hu19,huE⟩ := prepare_or x w hw v H.fits H.flag92
  have hU := H.carry hu huK (hu40.symm ▸ H.flag40) hu92
  have h18 : u 18 = (bodyId t p a (prevSlot j)).val := by
    rw [hu18,H.index]
    dsimp only [i]
    rw [bodyId_value,bodyId_value,branchSlot_value,prevSlot_value]
    let P := t.val*(B*(S*slots S))+p.val*(S*slots S)+a.val*slots S
    change (P+(1+3*j.val+2)+2)-3 = P+3*j.val+2
    rw [show P+(1+3*j.val+2)+2 = P+3*j.val+2+3 by omega,Nat.add_sub_cancel]
  have h19 : u 19 = (bodyId t p a (branchSlot j 1)).val := by
    rw [hu19,H.index]
    dsimp only [i]
    rw [bodyId_value,bodyId_value,branchSlot_value,branchSlot_value]
    let P := t.val*(B*(S*slots S))+p.val*(S*slots S)+a.val*slots S
    change (P+(1+3*j.val+2)+2)-1 = P+(1+3*j.val+1)+2
    rw [show P+(1+3*j.val+2)+2 = P+(1+3*j.val+1)+2+1 by omega,Nat.add_sub_cancel]
  obtain ⟨z,hz,hzK,hz40,hz92,hcount,hE⟩ := hU.issue (x:=x) ⟨h18,h19⟩
  exact ⟨z,hz,huK.before hzK,hz40,hz92,by simpa [huK 50 (by decide)] using hcount,or_seq x w v u z _ _ huE hE⟩

end Grid.Closed.Circuit
