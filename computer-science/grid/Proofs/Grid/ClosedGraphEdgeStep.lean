import Grid.ClosedGraphEvents

/-! Inspect a single ordered pair and perform the same conditional
delivery in the count and print passes. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph Complexity.Stream

instance (j : Slot) : Decidable (deliverySaved j) := by
  unfold deliverySaved PrintKeep
  infer_instance

private theorem base_check_safe : ∀ j : Slot, j ∈ baseSlots → j ∉ checkTouched := by decide
private theorem base_delivery_safe : ∀ j : Slot, j ∈ baseSlots → deliverySaved j := by decide

private theorem flags_delivery (v u : Values 96)
    (h : ∀ j, deliverySaved j → u j = v j) (hf : TransitionFlags v) : TransitionFlags u := by
  simpa only [TransitionFlags,h 21 (by decide),h 23 (by decide),h 40 (by decide),
    h 41 (by decide),h 92 (by decide)] using hf

def edgeStep (M : LogGraph.Machine q a) (p : Bool) : Program :=
  check M ≫ₛ ifPred 21 (deliver p .graph (fields 14 17 18)) .skip

theorem edge_step_changes (M : LogGraph.Machine q a) (bits : List Bool) (p : Bool) (k w : ℕ)
    (hw : 0 < w) (hk : k ≤ w) (cap : MainBounds M bits.length w)
    (v : Values 96) (hv : Fits v w) (hB : ReplayBase M bits.length p k v) (hf : TransitionFlags v)
    (hi : v 17 < vertexCount M bits.length) (hj : v 18 < vertexCount M bits.length)
    (hC : v 50+sendCount p (edgeEvent M bits (v 17) (v 18)) < 2^w) :
    ∃ z, Fits z w ∧ ReplayBase M bits.length p k z ∧ TransitionFlags z ∧
      z 17 = v 17 ∧ z 18 = v 18 ∧ z 19 = v 19 ∧ z 20 = v 20 ∧
      z 50 = v 50+sendCount p (edgeEvent M bits (v 17) (v 18)) ∧
      Changes (edgeStep M p) (.start bits) w v
        (sendRows p k (vertexCount M bits.length+3) (edgeEvent M bits (v 17) (v 18))) z := by
  let src := Grid.Closed.Tape.start bits
  let x : Fin (vertexCount M bits.length) := ⟨v 17,hi⟩
  let y : Fin (vertexCount M bits.length) := ⟨v 18,hj⟩
  obtain ⟨u,hu,huF,hu21,huK,huE⟩ := check_changes M bits w v hv hw (pairCapacity _ _ _ cap) hB.1.1 hf x y rfl rfl
  have huB : ReplayBase M bits.length p k u := base_preserved (fun j h => huK j (base_check_safe j h)) hB
  have hEdge : CheckedEdge M bits (v 17) (v 18) = checkPair M bits.get x y := by
    simp [CheckedEdge,hi,hj,x,y]
  have hu50 : u 50 = v 50 := huK 50 (by decide)
  by_cases h : CheckedEdge M bits (v 17) (v 18) = true
  · have hF : u 21 = true.toNat := by rw [hu21,← hEdge,h]
    have hR : u ∘ fields 14 17 18 = load (vertexCount M bits.length) 0 0 (v 17) (v 18) 0 := by
      rw [fields_value u _ _ _ huB.2.1,huB.2.1,huB.1.2.1,huK 17 (by decide),huK 18 (by decide)]
    obtain ⟨z,hz,hz50,hzK,hzE⟩ :=
      deliver_changes src w k (vertexCount M bits.length+3) u hu p (fields 14 17 18)
        (fields_data 14 17 18 (by decide) (by decide) (by decide)) .graph _ hR
        (fun h => ⟨hk,cap.rows.le,(pairCapacity _ _ _ cap).2.2.1,huB.2.2 h,graph_refs _ _ _ hi hj⟩)
        (fun hp => by simpa [hp,edgeEvent,h,sendCount,hu50] using hC)
    refine ⟨z,hz,base_preserved (fun j hj => hzK j (base_delivery_safe j hj)) huB,flags_delivery u z hzK huF,
      (hzK 17 (by decide)).trans (huK 17 (by decide)),(hzK 18 (by decide)).trans (huK 18 (by decide)),
      (hzK 19 (by decide)).trans (huK 19 (by decide)),(hzK 20 (by decide)).trans (huK 20 (by decide)),?_,?_⟩
    · simpa only [edgeEvent,h,if_true,hu50] using hz50
    · rw [edgeEvent,if_pos h]
      exact huE.seq (branch_flag src w u hw 21 true hF _ _ hzE)
  · have hF : u 21 = false.toNat := by
      rw [hu21,← hEdge,Bool.eq_false_iff.mpr h]
    refine ⟨u,hu,huB,huF,huK 17 (by decide),huK 18 (by decide),huK 19 (by decide),huK 20 (by decide),?_,?_⟩
    · cases p <;> simpa [edgeEvent,h,sendCount,rowCount] using hu50
    · have hZ : sendRows p k (vertexCount M bits.length+3) (edgeEvent M bits (v 17) (v 18)) = [] := by
        rw [edgeEvent,if_neg h]
        cases p <;> rfl
      rw [hZ]
      exact huE.seq (branch_flag src w u hw 21 false hF _ _ (.skip _))

end Grid.Closed.Graph
