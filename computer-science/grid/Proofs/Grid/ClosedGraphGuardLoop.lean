import Grid.ClosedGraphOrder

/-! Emit the preamble's guard rows in order. The comparison flag
may change while the environment and the replay registers persist. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph Complexity.Stream

def RemainingFlags (v : Values 96) : Prop :=
  v 19 < 2 ∧ v 20 < 2 ∧ v 21 < 2 ∧ v 40 < 2 ∧ v 41 < 2 ∧ v 92 < 2

def ReplayReady (M : LogGraph.Machine q a) (n : ℕ) (p : Bool) (k : ℕ) (v : Values 96) : Prop :=
  ReplayBase M n p k v ∧ RemainingFlags v

def Guarded (M : LogGraph.Machine q a) (n : ℕ) (p : Bool) (k : ℕ) (v : Values 96) : Prop :=
  ReplayReady M n p k v ∧ v 23 < 2

theorem Guarded.toEdgeReady {M : LogGraph.Machine q a} {n : ℕ} {p : Bool} {k : ℕ} {v : Values 96}
    (h : Guarded M n p k v) : EdgeReady M n p k v := by
  obtain ⟨⟨hB,_,_,h21,h40,h41,h92⟩,h23⟩ := h
  exact ⟨hB,h21,h23,h40,h41,h92⟩

private def guardCompare : Comparison 96 := ⟨![23,93,94],by decide⟩
private instance (i : Slot) : Decidable (guardCompare.Other i) := by unfold guardCompare Comparison.Other; infer_instance

def guardLoop : ReplayLoop 96 := ⟨⟨16,12,guardCompare,by decide,by decide,by decide⟩,50,by decide,by decide⟩

private instance (i : Slot) : Decidable (guardLoop.range.cmp.Other i) :=
  inferInstanceAs (Decidable (guardCompare.Other i))

private def guardStableSlots : List Slot := baseSlots ++ [19,20,21,40,41,92]

private theorem ready_preserved {M : LogGraph.Machine q a} {n : ℕ} {p : Bool} {k : ℕ} {v u : Values 96}
    (h : ∀ j ∈ guardStableSlots, u j = v j) (hv : ReplayReady M n p k v) : ReplayReady M n p k u := by
  refine ⟨base_preserved (fun j hj => h j (List.mem_append.mpr (Or.inl hj))) hv.1,?_⟩
  simpa only [RemainingFlags,h 19 (by decide),h 20 (by decide),h 21 (by decide),h 40 (by decide),
    h 41 (by decide),h 92 (by decide)] using hv.2

private theorem guard_stable (M : LogGraph.Machine q a) (n : ℕ) (p : Bool) (k : ℕ) :
    guardLoop.range.Stable (fun _ => ReplayReady M n p k) := by
  intro _ v z h hI
  have H : ∀ j : Slot, j ∈ guardStableSlots → j ≠ guardLoop.range.cur ∧ guardLoop.range.cmp.Other j := by decide
  exact ready_preserved (fun j hj => h j (H j hj).1 (H j hj).2) hI

theorem deliver_guarded (M : LogGraph.Machine q a) (bits : List Bool) (p : Bool) (k w : ℕ)
    (hk : k ≤ w) (cap : MainBounds M bits.length w) (v : Values 96) (hv : Fits v w)
    (hI : Guarded M bits.length p k v) (f : DataSlots) (hf : IsPrintData f) (t : Tag) (R : Grid.Complexity.Stream.File)
    (hR : v ∘ f = R)
    (hBounds : ∀ b ∈ code t, ∀ e ∈ b.pos ++ b.neg, e.eval R < vertexCount M bits.length+3)
    (hC : p = false → v 50+rowCount [(t,R)] < 2^w) :
    ∃ z, Fits z w ∧ Guarded M bits.length p k z ∧ z 16 = v 16 ∧
      z 50 = v 50+sendCount p [(t,R)] ∧
      Changes (deliver p t f) (.start bits) w v (sendRows p k (vertexCount M bits.length+3) [(t,R)]) z := by
  obtain ⟨z,hz,hz50,hzK,hzE⟩ := deliver_changes (.start bits) w k (vertexCount M bits.length+3) v hv p f hf t R hR
    (fun h => ⟨hk,cap.rows.le,(pairCapacity _ _ _ cap).2.2.1,hI.1.1.2.2 h,hBounds⟩) hC
  have H : ∀ j : Slot, j ∈ guardStableSlots → deliverySaved j := by decide
  exact ⟨z,hz,⟨ready_preserved (fun j hj => hzK j (H j hj)) hI.1,(hzK 23 (by decide)).symm ▸ hI.2⟩,
    hzK 16 (by decide),hz50,hzE⟩

private theorem guard_poll (M : LogGraph.Machine q a) (bits : List Bool) (p : Bool) (k w : ℕ)
    (hk : k ≤ w) (cap : MainBounds M bits.length w) :
    guardLoop.Polled p k (vertexCount M bits.length+3) (vertexCount M bits.length+2) (ReplayReady M bits.length p k)
      (guardEvent (vertexCount M bits.length)) (deliver p .guard (fields 16 14 14)) (.start bits) w := by
  intro v hv hI _ hi hf hc
  change v 16 < vertexCount M bits.length+2 at hi
  have hR : v ∘ fields 16 14 14 = load (vertexCount M bits.length) 0 (v 16) 0 0 0 := by
    rw [fields_value v _ _ _ hI.1.2.1,hI.1.2.1,hI.1.1.2.1]
  obtain ⟨z,hz,hzI,hz16,hz50,hzE⟩ := deliver_guarded M bits p k w hk cap v hv ⟨hI,hf⟩
    _ (fields_data 16 14 14 (by decide) (by decide) (by decide)) .guard _ hR (guard_refs _ _ hi)
    (fun h => by simpa [h,sendCount,guardEvent] using hc)
  exact ⟨z,hz,hzI.1,hzI.1.1.1.2.2.2.1,hz16,hzI.2,hz50,hzE⟩

def sweepGuards (p : Bool) : Program :=
  erase 16 ≫ₛ guardLoop.range.program (deliver p .guard (fields 16 14 14))

def guardRows (m : ℕ) := replayPrefix (guardEvent m) (m+2)

theorem guard_changes (M : LogGraph.Machine q a) (bits : List Bool) (p : Bool) (k w : ℕ)
    (hw : 0 < w) (hk : k ≤ w) (cap : MainBounds M bits.length w)
    (v : Values 96) (hv : Fits v w) (hI : Guarded M bits.length p k v)
    (hC : v 50+sendCount p (guardRows (vertexCount M bits.length)) < 2^w) :
    ∃ z, Fits z w ∧ Guarded M bits.length p k z ∧
      z 50 = v 50+sendCount p (guardRows (vertexCount M bits.length)) ∧
      Changes (sweepGuards p) (.start bits) w v
        (sendRows p k (vertexCount M bits.length+3) (guardRows (vertexCount M bits.length))) z := by
  let src := Grid.Closed.Tape.start bits
  let a := Function.update v 16 0
  have ha := updates_fit hv 16 0 (Nat.two_pow_pos w)
  have he : ∀ j ∈ guardStableSlots, a j = v j := by
    intro j h
    have H : ∀ j : Slot, j ∈ guardStableSlots → j ≠ 16 := by decide
    simp [a,H _ h]
  have haI := ready_preserved he hI.1
  have haF : a guardLoop.range.cmp.flag < 2 := by simpa [a,guardLoop,guardCompare] using hI.2
  obtain ⟨z,hz,hzI,_,_,hz23,hz50,hzE⟩ := guardLoop.program_changes p k (vertexCount M bits.length+3)
    (vertexCount M bits.length+2) _ (guard_stable M bits.length p k) _ _ src w hw (guard_poll M bits p k w hk cap)
    a ha haI (by simp [a,guardLoop]) haI.1.1.2.2.2.1 haF (by simpa [a,guardLoop,guardRows] using hC)
  have hZero : z 23 = 0 := hz23
  exact ⟨z,hz,⟨hzI,hZero.symm ▸ (by decide : (0 : ℕ) < 2)⟩,by simpa [a,guardLoop,guardRows] using hz50,
    (erase_changes src w v 16).seq hzE⟩

end Grid.Closed.Graph
