import Grid.RSpaceReconstruct

/-! Lift a total structured witness program to acceptance by physical
reachability. Guided determinism compares each reconstructed prefix
with one complete computation on the same witness. -/
namespace Grid.Register.RSpace.Choice
open Closed

def withVerdict (p : Script r) (test : Closed.Test r) : Table r :=
  p.assemble 0 p.length ++ [.local (.jumpIf test (p.length+1) (p.length+2))]

@[simp] theorem verdict_length (p : Script r) (test : Closed.Test r) :
    (withVerdict p test).length = p.length+1 := by simp [withVerdict]

def accepting (p : Script r) (test : Closed.Test r) : Fin ((withVerdict p test).length+2) :=
  ⟨p.length+1,by simp⟩

def endLabel (p : Script r) (b : Bool) : ℕ := if b then p.length+1 else p.length+2

theorem terminal (m : Table r) (a : Fin (m.length+2)) {s t : GuidedState r m.length}
    (hh : m.get? (pc s.1.1).val = none) (h : guided m a s t) : False := by
  obtain ⟨c,hc,_⟩ := h
  simp [physical,checkedWithEnd,hh,Bind.bind,Option.bind] at hc

theorem terminal_prefix {m : Table r} {a : Fin (m.length+2)} {s t : GuidedState r m.length}
    (hh : m.get? (pc s.1.1).val = none) (h : Guided m a s t) : s=t := by
  rcases h.cases_head with h|⟨u,hu,_⟩
  · exact h
  · exact False.elim (terminal m a hh hu)

theorem verdict_halt (p : Script r) (test : Closed.Test r) (b endp : Bool) (s : Closed.Store r) :
    (withVerdict p test).get? (pc (location (withVerdict p test) (endLabel p b) endp s).1).val = none := by
  rw [location_in (by cases b <;> simp [endLabel]),pc_code]
  apply List.get?_eq_none.mpr
  cases b <;> simp [endLabel]

theorem accepting_halt (p : Script r) (test : Closed.Test r)
    (s : TrackGraph.State r (2*((withVerdict p test).length+2)))
    (h : s.1 ∈ (physical (withVerdict p test) (accepting p test)).accepting) :
    (withVerdict p test).get? (pc s.1).val = none := by
  simp only [physical,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h <;> rw [h,pc_code] <;> apply List.get?_eq_none.mpr <;> simp [accepting]

theorem verdict_accepts (p : Script r) (test : Closed.Test r) (b endp : Bool) (s : Closed.Store r) :
    (location (withVerdict p test) (endLabel p b) endp s).1 ∈
      (physical (withVerdict p test) (accepting p test)).accepting ↔ b = true := by
  rw [location_in (by cases b <;> simp [endLabel])]
  simp only [physical,Finset.mem_insert,Finset.mem_singleton]
  cases b with
  | true => cases endp <;> simp [endLabel,accepting]
  | false =>
    constructor
    · rintro (h|h) <;> have H := congrArg (fun k => (pc k).val) h <;>
        simp [endLabel,accepting] at H
    · intro h; contradiction

theorem runVerdict {p : Script r} {s t : Closed.Store r} {x y : List Bool}
    (h : Eval p s x t y) (test : Closed.Test r) (b : Bool) (ht : test.eval t = b) :
    ∃ c : Bool, Guided (withVerdict p test) (accepting p test)
      (((physical (withVerdict p test) (accepting p test)).start,s),x)
      (location (withVerdict p test) (endLabel p b) c t,y) := by
  let m := withVerdict p test
  let a := accepting p test
  have seg : Segment m (p.assemble 0 p.length) 0 := by
    change Segment (p.assemble 0 p.length ++ _) _ 0
    intro j hj
    simp [List.get?_append hj]
  obtain ⟨c,_,H⟩ := guided_replay h m a false (by simp) 0 p.length seg (by simp [m]) (by simp [m]; omega)
  have en : p.entry 0 p.length = 0 := by unfold Script.entry; split <;> omega
  rw [en,location_in (by omega)] at H
  have he : m.get? p.length = some (.local (.jumpIf test (p.length+1) (p.length+2))) := by
    change (p.assemble 0 p.length ++ [Instruction.local (.jumpIf test (p.length+1) (p.length+2))]).get? p.length = _
    rw [List.get?_append_right (by simp),Script.assemble_length,Nat.sub_self,List.get?_cons_zero]
  have edge := step_guided_local m a t y p.length (endLabel p b) c (by simp [m]; omega)
    (by cases b <;> simp [m,endLabel]) (.jumpIf test (p.length+1) (p.length+2)) he
    (by simp [Closed.Instruction.next,ht,endLabel])
  exact ⟨c,H.tail edge⟩

theorem fromTotal (p : Script r) (test : Closed.Test r) (answer : List Bool → List Bool → Bool)
    (total : ∃ K : ℕ, ∀ x w : List Bool, ∃ t tail,
      Eval p (Closed.Store.start r x) w t tail ∧ test.eval t = answer x w ∧
      ∀ i, (t.work i).size ≤ K*LogGraph.logWidth x.length) :
    ∃ q c, ∃ P : TrackGraph.Program r q c, P.LogBound ∧
      ∀ x, P.Accepts x ↔ ∃ w, answer x w = true := by
  let m := withVerdict p test
  let a := accepting p test
  let P := physical m a
  obtain ⟨K,H⟩ := total
  have hU : Relator.RightUnique (guided m a) := @guided_deterministic r m a
  refine ⟨_,_,P,⟨K,?_⟩,?_⟩
  · intro x s hs i
    obtain ⟨w,_,P0⟩ := reconstruct hs
    obtain ⟨t,tail,E,ha,hsize⟩ := H x w
    obtain ⟨c,Q⟩ := runVerdict E test (answer x w) ha
    have H := Relation.ReflTransGen.total_of_right_unique hU P0 Q
    have hpath : Steps m a s (location m (endLabel p (answer x w)) c t) := by
      rcases H with h|h
      · exact Guided.erase h
      · have he := terminal_prefix (verdict_halt p test (answer x w) c t) h
        have hl : location m (endLabel p (answer x w)) c t = s := congrArg Prod.fst he
        rw [hl]
    exact (hpath.mono i).trans (hsize i)
  · intro x
    constructor
    · rintro ⟨s,hs,haccept⟩
      obtain ⟨w,_,P0⟩ := reconstruct hs
      obtain ⟨t,tail,E,ha,_⟩ := H x w
      obtain ⟨c,Q⟩ := runVerdict E test (answer x w) ha
      have H := Relation.ReflTransGen.total_of_right_unique hU P0 Q
      have he : s = location m (endLabel p (answer x w)) c t := by
        rcases H with h|h
        · exact congrArg Prod.fst (terminal_prefix (accepting_halt p test s haccept) h)
        · exact (congrArg Prod.fst (terminal_prefix (verdict_halt p test (answer x w) c t) h)).symm
      refine ⟨w,(verdict_accepts p test _ c t).mp ?_⟩
      rw [← he]
      exact haccept
    · rintro ⟨w,hw⟩
      obtain ⟨t,tail,E,ha,_⟩ := H x w
      obtain ⟨c,Q⟩ := runVerdict E test (answer x w) ha
      exact ⟨_,Q.erase,(verdict_accepts p test _ c t).mpr hw⟩

end Grid.Register.RSpace.Choice
