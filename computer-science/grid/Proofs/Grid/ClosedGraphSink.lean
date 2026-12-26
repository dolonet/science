import Grid.ClosedGraphMeaning

/-! Edges into label zero are precisely those from an accepting
configuration. The finite-state list is fixed read-only program text. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph

def sinkRow (M : LogGraph.Machine q a) (i : Fin q) : Program :=
  if i ∈ M.accepting then testConst 40 26 i.val ≫ₛ ifPred 40 (setPred 21 true) .skip else .skip

def sinkTouched : List Slot := 21::testRegisters

def SinkHit (M : LogGraph.Machine q a) (v : Values 96) (i : Fin q) : Prop :=
  i ∈ M.accepting ∧ v 26 = i.val

instance (M : LogGraph.Machine q a) (v : Values 96) (i : Fin q) : Decidable (SinkHit M v i) := by
  unfold SinkHit
  infer_instance

private theorem sink_one (M : LogGraph.Machine q a) (i : Fin q) (input : Grid.Closed.Tape) (w : ℕ) (hw : 0 < w)
    (v : Values 96) (hv : Fits v w) (hQ : q ≤ 2^w) (h40 : v 40 < 2) (b : Bool) (h21 : v 21 = b.toNat) :
    ∃ z, Fits z w ∧ z 40 < 2 ∧ z 21 = (b || decide (SinkHit M v i)).toNat ∧
      (∀ j, j ∉ sinkTouched → z j = v j) ∧ Changes (sinkRow M i) input w v [] z := by
  by_cases h : i ∈ M.accepting
  · obtain ⟨u,⟨hu,hu40,huK⟩,huE⟩ := test_const_changes input w v hv hw h40 26 (by decide) i.val (i.isLt.trans_le hQ)
    have hU : u 40 < 2 := hu40.symm ▸ flag_lt_two _
    have hu21 : u 21 = b.toNat := (huK 21 (by decide)).trans h21
    by_cases hV : v 26 = i.val
    · let z := Function.update u 21 1
      have hz := updates_fit hu 21 1 (below_pow w hw)
      have hF : u 40 = true.toNat := by simpa [hV] using hu40
      have hzE := setPred_changes input w u 21 true hw hu (hu21.symm ▸ flag_lt_two b)
      refine ⟨z,hz,by simpa [z] using hU,by simp [z,SinkHit,h,hV],?_,?_⟩
      · intro j hj
        have hK : j ≠ 21 := fun e => hj (e.symm ▸ List.mem_cons_self ..)
        simpa [z,hK] using huK j (fun e => hj (List.mem_cons_of_mem _ e))
      · simpa only [sinkRow,h,if_true] using huE.seq (branch_flag input w u hw 40 true hF _ _ hzE)
    · have hF : u 40 = false.toNat := by simpa [hV] using hu40
      refine ⟨u,hu,hU,by simpa [SinkHit,h,hV] using hu21,fun j hj => huK j (fun e => hj (List.mem_cons_of_mem _ e)),?_⟩
      simpa only [sinkRow,h,if_true] using huE.seq (branch_flag input w u hw 40 false hF _ _ (.skip _))
  · exact ⟨v,hv,h40,by simpa [SinkHit,h] using h21,fun _ _ => rfl,by simp only [sinkRow,h,if_false]; exact .skip _⟩

private theorem sink_any (M : LogGraph.Machine q a) (v z : Values 96) (h : z 26 = v 26) (l : List (Fin q)) :
    l.any (fun i => decide (SinkHit M z i)) = l.any (fun i => decide (SinkHit M v i)) := by
  congr
  funext i
  simp [SinkHit,h]

theorem sink_rows (M : LogGraph.Machine q a) (l : List (Fin q))
    (input : Grid.Closed.Tape) (w : ℕ) (hw : 0 < w) (v : Values 96) (hv : Fits v w)
    (hQ : q ≤ 2^w) (h40 : v 40 < 2) (b : Bool) (h21 : v 21 = b.toNat) :
    ∃ z, Fits z w ∧ z 40 < 2 ∧ z 21 = (b || l.any (fun i => decide (SinkHit M v i))).toNat ∧
      (∀ j, j ∉ sinkTouched → z j = v j) ∧ Changes (commands (l.map (sinkRow M))) input w v [] z := by
  induction l generalizing v b with
  | nil => exact ⟨v,hv,h40,by simpa using h21,fun _ _ => rfl,.skip _⟩
  | cons i l ih =>
    obtain ⟨u,hu,hu40,hu21,huK,huE⟩ := sink_one M i input w hw v hv hQ h40 b h21
    obtain ⟨z,hz,hz40,hz21,hzK,hzE⟩ := ih u hu hu40 _ hu21
    refine ⟨z,hz,hz40,?_,fun j hj => (hzK j hj).trans (huK j hj),huE.seq hzE⟩
    simpa only [List.any,Bool.or_assoc,sink_any M v u (huK 26 (by decide)) l] using hz21

theorem sink_rows_meaning (M : LogGraph.Machine q a) (v : Values 96) (s : Fin q) (h : v 26 = s.val) :
    (List.finRange q).any (fun i => decide (SinkHit M v i)) = decide (s ∈ M.accepting) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨hI,e⟩ := (decide_eq_true_eq.mp hi : SinkHit M v i)
    exact (Fin.ext (h.symm.trans e) : s = i).symm ▸ hI
  · intro hs
    exact ⟨s,List.mem_finRange s,decide_eq_true_eq.mpr ⟨hs,h⟩⟩

end Grid.Closed.Graph
