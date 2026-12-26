import Grid.ClosedGraphTests

/-! A failed requirement exits immediately. Passing all the tests
executes the closed continuation, with the original scratch slots reused. -/
namespace Grid.Closed.Graph
open Register Code Macro

abbrev Tests := List (Program × Bool)

theorem required_changes (input : Grid.Closed.Tape) (w : ℕ) (hw : 0 < w)
    (I : Values 96 → Prop) (O : Bool → Values 96 → Prop) (ending : Program)
    (l : Tests)
    (stable : ∀ v u b, I v → TestResult v u w b → I u)
    (checks : ∀ x ∈ l, ∀ v, I v →
      ∃ u, TestResult v u w x.2 ∧ Changes x.1 input w v [] u)
    (finish : ∀ v, I v → ∃ u, O true u ∧ Changes ending input w v [] u)
    (reject : ∀ v, I v → O false v) (v : Values 96) (hv : I v) :
    ∃ u, O (l.all Prod.snd) u ∧ Changes (require (l.map Prod.fst) ending) input w v [] u := by
  induction l generalizing v with
  | nil => exact finish v hv
  | cons x l ih =>
    obtain ⟨u,hu,huE⟩ := checks x (List.mem_cons_self ..) v hv
    have huI := stable v u x.2 hv hu
    have hflag := hu.2.1
    cases hx : x.2
    · refine ⟨u,?_,huE.seq ?_⟩
      · simpa [List.all,hx] using reject u huI
      · exact branch_flag input w u hw 40 false (hx ▸ hflag) _ _ (.skip _)
    · obtain ⟨z,hz,hzE⟩ := ih (fun y hy => checks y (List.mem_cons_of_mem _ hy)) u huI
      refine ⟨z,?_,huE.seq ?_⟩
      · simpa [List.all,hx] using hz
      · exact branch_flag input w u hw 40 true (hx ▸ hflag) _ _ hzE

end Grid.Closed.Graph
