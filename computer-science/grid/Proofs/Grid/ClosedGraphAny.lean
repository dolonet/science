import Grid.ClosedGraphTransition

/-! The disjunction of local transition tests uses only a single
result flag. The transition list appears in the read-only program. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph

abbrev Choice (q a : ℕ) := Fin q × InputSymbol × Fin a × LogGraph.Instruction q a

def viable (v : Values 96) (t : Choice q a) : Bool :=
  decide (validTransition v t.1 t.2.1 t.2.2.1 t.2.2.2)

def testChoice (t : Choice q a) : Program :=
  ifPred 21 .skip (transitionCheck t.1 t.2.1 t.2.2.1 t.2.2.2)

private theorem capacity_same {v u : Values 96} {w q a : ℕ}
    (hK : ∀ j, j ∉ transitionTouched → u j = v j) (h : TransitionCapacity v w q a) : TransitionCapacity u w q a := by
  simpa only [TransitionCapacity,hK 5 (by decide),hK 6 (by decide),hK 27 (by decide),hK 28 (by decide),
    hK 31 (by decide),hK 32 (by decide)] using h

private theorem cells_same {v u : Values 96} (hK : ∀ j, j ∉ transitionTouched → u j = v j) (write : ℕ) :
    allCells u write (u 6) ↔ allCells v write (v 6) := by
  calc
    allCells u write (u 6) ↔ allCells v write (u 6) := by
      simp only [allCells,sameCell,hK 5 (by decide),hK 6 (by decide),hK 28 (by decide),
        hK 29 (by decide),hK 33 (by decide)]
    _ ↔ allCells v write (v 6) := by rw [hK 6 (by decide)]

private theorem viable_same {v u : Values 96} (hK : ∀ j, j ∉ transitionTouched → u j = v j)
    (t : Choice q a) : viable u t = viable v t := by
  unfold viable
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,validTransition,transitionTests,List.all,hK 26 (by decide),hK 34 (by decide),
    hK 35 (by decide),hK 30 (by decide),hK 27 (by decide),hK 28 (by decide),hK 31 (by decide),
    hK 32 (by decide),cells_same hK]

private theorem any_same {v u : Values 96} (hK : ∀ j, j ∉ transitionTouched → u j = v j)
    (l : List (Choice q a)) : l.any (viable u) = l.any (viable v) := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [List.any,viable_same hK,ih]

theorem choices_changes (input : Grid.Closed.Tape) (w : ℕ) (hw : 0 < w)
    (l : List (Choice q a)) (v : Values 96) (hv : Fits v w)
    (cap : TransitionCapacity v w q a) (flags : TransitionFlags v) (b : Bool) (hb : v 21 = b.toNat) :
    ∃ z, Fits z w ∧ TransitionFlags z ∧ z 21 = (b || l.any (viable v)).toNat ∧
      (∀ j, j ∉ transitionTouched → z j = v j) ∧ Changes (commands (l.map testChoice)) input w v [] z := by
  induction l generalizing v b with
  | nil => exact ⟨v,hv,flags,by simpa using hb,fun _ _ => rfl,.skip _⟩
  | cons t l ih =>
    cases b
    · obtain ⟨u,hu,huFlags,hu21,huK,huE⟩ := transition_changes input w v hv hw cap flags t.1 t.2.1 t.2.2.1 t.2.2.2
      have hh : u 21 = (viable v t).toNat := by by_cases h : validTransition v t.1 t.2.1 t.2.2.1 t.2.2.2 <;> simp [h,viable,hu21,hb]
      obtain ⟨z,hz,hzFlags,hz21,hzK,hzE⟩ := ih u hu (capacity_same huK cap) huFlags (viable v t) hh
      refine ⟨z,hz,hzFlags,?_,fun j hj => (hzK j hj).trans (huK j hj),?_⟩
      · simpa only [List.any,Bool.false_or,any_same huK] using hz21
      · exact (branch_flag input w v hw 21 false hb _ _ huE).seq hzE
    · obtain ⟨z,hz,hzFlags,hz21,hzK,hzE⟩ := ih v hv cap flags true hb
      exact ⟨z,hz,hzFlags,by simpa using hz21,hzK,(branch_flag input w v hw 21 true hb _ _ (.skip _)).seq hzE⟩

end Grid.Closed.Graph
