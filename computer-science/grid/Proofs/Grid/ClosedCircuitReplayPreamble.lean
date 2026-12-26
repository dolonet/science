import Grid.ClosedCircuitReplayState

/-! The shared start and guard rows followed by the circuit's
polarity-dependent final-output row. -/
namespace Grid.Closed.Circuit
open Register Code Macro Complexity.Stream
open Graph (Slot Program deliverySaved sendRows sendCount rowCount ReplayLoop guardLoop)

private def preambleSlots : List Slot := fixedSlots ++ [20,40,56,92]

private theorem retain_preamble {I : Values 96 → Prop} {m out : ℕ} (spec : ReplayLayout I m out)
    {emit : Bool} {k : ℕ} {v u : Values 96} (h : BeforeGates I emit k v)
    (keep : ∀ j ∈ preambleSlots, u j = v j) : BeforeGates I emit k u :=
  ⟨h.1.kept spec (fun j hj => keep j (List.mem_append.mpr (Or.inl hj))) (keep 56 (by decide))
    (keep 40 (by decide)) (keep 92 (by decide)),(keep 20 (by decide)).symm ▸ h.2⟩

private theorem deliver_ready {I : Values 96 → Prop} {m out : ℕ} (spec : ReplayLayout I m out)
    (bits : List Bool) (emit : Bool) (k w : ℕ) (hk : k ≤ w) (hSize : m+3 < 2^w) (h4 : 4 ≤ 2^w)
    (v : Values 96) (hv : Fits v w) (hI : Ready I emit k v) (f : Reg → Slot) (hf : Graph.IsPrintData f)
    (t : Tag) (R : Grid.Complexity.Stream.File) (hR : v ∘ f = R)
    (hExpr : ∀ b ∈ code t, ∀ e ∈ b.pos ++ b.neg, e.eval R < m+3)
    (hC : emit = false → v 50+rowCount [(t,R)] < 2^w) :
    ∃ z, Fits z w ∧ Ready I emit k z ∧ z 16 = v 16 ∧ z 50 = v 50+sendCount emit [(t,R)] ∧
      Changes (deliver emit t f) (.start bits) w v (sendRows emit k (m+3) [(t,R)]) z := by
  obtain ⟨z,hz,hz50,hzK,hzE⟩ := Graph.deliver_changes (.start bits) w k (m+3) v hv emit f hf t R hR
    (fun h => ⟨hk,hSize.le,h4,hI.1.1.2.1 h,hExpr⟩) hC
  have H : ∀ j : Slot, j ∈ preambleSlots → deliverySaved j := by decide
  exact ⟨z,hz,⟨retain_preamble spec hI.1 (fun j hj => hzK j (H j hj)),(hzK 23 (by decide)).symm ▸ hI.2⟩,
    hzK 16 (by decide),hz50,hzE⟩

private theorem guard_stable {I : Values 96 → Prop} {m out : ℕ} (spec : ReplayLayout I m out)
    (emit : Bool) (k : ℕ) : guardLoop.range.Stable (fun _ => BeforeGates I emit k) := by
  intro _ v z h hI
  have H : ∀ j : Slot, j ∈ preambleSlots → j ≠ guardLoop.range.cur ∧ guardLoop.range.cmp.Other j := by decide
  exact retain_preamble spec hI (fun j hj => h j (H j hj).1 (H j hj).2)

private theorem guard_updates {I : Values 96 → Prop} {m out : ℕ} (spec : ReplayLayout I m out)
    (bits : List Bool) (emit : Bool) (k w : ℕ) (hk : k ≤ w) (hSize : m+3 < 2^w) (h4 : 4 ≤ 2^w) :
    guardLoop.Polled emit k (m+3) (m+2) (BeforeGates I emit k)
      (Graph.guardEvent m) (deliver emit .guard (fields 16 14 14)) (.start bits) w := by
  intro v hv hI _ hi hf hc
  change v 16 < m+2 at hi
  have hZero := spec.zero v hI.1.1
  have hR : v ∘ fields 16 14 14 = load m 0 (v 16) 0 0 0 := by
    rw [fields,Graph.fields_value v _ _ _ hZero,hZero,spec.gates v hI.1.1]
  obtain ⟨u,hu,huI,hu16,hu50,huE⟩ := deliver_ready spec bits emit k w hk hSize h4 v hv ⟨hI,hf⟩ _
    (Graph.fields_data 16 14 14 (by decide) (by decide) (by decide)) .guard _ hR (Graph.guard_refs m _ hi)
    (fun h => by simpa [h,Graph.guardEvent,sendCount] using hc)
  exact ⟨u,hu,huI.1,spec.guards u huI.1.1.1,hu16,huI.2,hu50,huE⟩

private theorem circuit_guards {I : Values 96 → Prop} {m out : ℕ} (spec : ReplayLayout I m out)
    (bits : List Bool) (emit : Bool) (k w : ℕ) (hw : 0 < w) (hk : k ≤ w)
    (hSize : m+3 < 2^w) (h4 : 4 ≤ 2^w) (v : Values 96) (hv : Fits v w) (hI : Ready I emit k v)
    (hC : v 50+sendCount emit (Graph.guardRows m) < 2^w) :
    ∃ z, Fits z w ∧ Ready I emit k z ∧ z 50 = v 50+sendCount emit (Graph.guardRows m) ∧
      Changes (erase 16 ≫ₛ guardLoop.range.program (deliver emit .guard (fields 16 14 14))) (.start bits) w v
        (sendRows emit k (m+3) (Graph.guardRows m)) z := by
  let src := Grid.Closed.Tape.start bits
  let a := Function.update v 16 0
  have ha := updates_fit hv 16 0 (Nat.two_pow_pos w)
  have he : ∀ j ∈ preambleSlots, a j = v j := by
    intro j h
    have H : ∀ j : Slot, j ∈ preambleSlots → j ≠ 16 := by decide
    simp [a,H _ h]
  have haI := retain_preamble spec hI.1 he
  have hA : a guardLoop.range.cur = 0 := by change a 16 = 0; simp [a]
  have hF : a guardLoop.range.cmp.flag < 2 := by change a 23 < 2; simpa [a] using hI.2
  obtain ⟨z,hz,hzI,_,_,hz23,hz50,hzE⟩ := guardLoop.program_changes emit k (m+3) (m+2) _ (guard_stable spec emit k)
    _ _ src w hw (guard_updates spec bits emit k w hk hSize h4) a ha haI hA (spec.guards a haI.1.1) hF
    (by change a 50+sendCount emit (Graph.guardRows m) < 2^w; simpa [a] using hC)
  have hZero : z 23 = 0 := hz23
  exact ⟨z,hz,⟨hzI,by simp [hZero]⟩,by simpa [a,guardLoop] using hz50,(erase_changes src w v 16).seq hzE⟩

def preambleCode (emit polarity : Bool) : Graph.Program :=
  deliver emit .start (fields 14 14 14) ≫ₛ erase 16 ≫ₛ
    guardLoop.range.program (deliver emit .guard (fields 16 14 14)) ≫ₛ
    deliver emit (.finish (!polarity)) (fields 14 13 14)

def preambleEvents (m out : ℕ) (polarity : Bool) : List Record :=
  Graph.startEvent m ++ Graph.guardRows m ++ finishEvent m out polarity

theorem preamble_changes {I : Values 96 → Prop} {m out : ℕ} (spec : ReplayLayout I m out)
    (bits : List Bool) (emit polarity : Bool) (k w : ℕ) (hw : 0 < w) (hk : k ≤ w)
    (hSize : m+3 < 2^w) (h4 : 4 ≤ 2^w) (ho : out < m) (v : Values 96) (hv : Fits v w) (hI : Ready I emit k v)
    (hC : v 50+sendCount emit (preambleEvents m out polarity) < 2^w) :
    ∃ z, Fits z w ∧ Ready I emit k z ∧ z 50 = v 50+sendCount emit (preambleEvents m out polarity) ∧
      Changes (preambleCode emit polarity) (.start bits) w v
        (sendRows emit k (m+3) (preambleEvents m out polarity)) z := by
  have hTotal := hC
  simp only [preambleEvents,Graph.sendCount_append] at hTotal
  have hZero := spec.zero v hI.1.1.1
  have hR : v ∘ fields 14 14 14 = load m 0 0 0 0 0 := by
    rw [fields,Graph.fields_value v _ _ _ hZero,hZero,spec.gates v hI.1.1.1]
  obtain ⟨a,ha,haI,_,ha50,haE⟩ := deliver_ready spec bits emit k w hk hSize h4 v hv hI _
    (Graph.fields_data 14 14 14 (by decide) (by decide) (by decide)) .start _ hR (Graph.start_refs m)
    (fun hp => by
      have hh : v 50+sendCount emit (Graph.startEvent m) < 2^w := by omega
      simpa only [Graph.startEvent,hp,sendCount,if_false] using hh)
  change a 50 = v 50+sendCount emit (Graph.startEvent m) at ha50
  obtain ⟨b,hb,hbI,hb50,hbE⟩ := circuit_guards spec bits emit k w hw hk hSize h4 a ha haI (by omega)
  have hbZero := spec.zero b hbI.1.1.1
  have hR' : b ∘ fields 14 13 14 = load m 0 0 out 0 0 := by
    rw [fields,Graph.fields_value b _ _ _ hbZero,hbZero,spec.gates b hbI.1.1.1,spec.output b hbI.1.1.1]
  obtain ⟨z,hz,hzI,_,hz50,hzE⟩ := deliver_ready spec bits emit k w hk hSize h4 b hb hbI _
    (Graph.fields_data 14 13 14 (by decide) (by decide) (by decide)) (.finish (!polarity)) _ hR'
    (finish_refs m out ho polarity) (fun hp => by
      have hh : b 50+sendCount emit (finishEvent m out polarity) < 2^w := by omega
      simpa only [finishEvent,hp,sendCount,if_false] using hh)
  refine ⟨z,hz,hzI,?_,?_⟩
  · rw [preambleEvents,Graph.sendCount_append,Graph.sendCount_append]
    change z 50 = b 50+sendCount emit (finishEvent m out polarity) at hz50
    omega
  · simpa only [preambleEvents,Graph.sendRows_append,List.append_assoc,Graph.startEvent,finishEvent] using
      haE.seq (hbE.seq_right hzE)

end Grid.Closed.Circuit
