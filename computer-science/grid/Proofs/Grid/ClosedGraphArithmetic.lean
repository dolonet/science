import Grid.ClosedFrameSemantics
import Grid.ClosedTargets

/-! Bind the verified arithmetic to the actual numeric addresses used by
the two reduction writers. All scratch slots are fixed program data. -/
namespace Grid.Closed.Graph
open Register Code Macro

def divideSlots : Fin 7 → Slot := ![81,82,83,92,93,94,90]

def divideBank : Division 96 := ⟨divideSlots,by decide⟩

def freshDivide (i : Slot) : Prop := ∀ j, i ≠ divideBank.slot j

theorem cp_changes (input : Tape) (w : ℕ) (v : Values 96) (dst src : Slot) :
    Changes (cp dst src) input w v [] (Function.update v dst (v src)) := by
  by_cases he : dst = src
  · subst src
    rw [cp,if_pos rfl,Function.update_eq_self]
    exact .skip _
  · rw [cp,if_neg he]
    exact copy_changes input w v (Ne.symm he)

theorem div_changes (input : Tape) (w : ℕ) (v : Values 96) (hv : Fits v w) (hw : 0 < w)
    {q rt a b : Slot} (dq : freshDivide q) (dr : freshDivide rt) (da : freshDivide a) (db : freshDivide b)
    (hqr : q ≠ rt) (hf : v 92 < 2) :
    ∃ z : Values 96, Fits z w ∧ z q = v a/v b ∧ z rt = v a%v b ∧ z 92 < 2 ∧
      (∀ j, freshDivide j → j ≠ q → j ≠ rt → z j = v j) ∧ Changes (div q rt a b) input w v [] z := by
  obtain ⟨u,hu,hKeep,hq,hr,hf',he⟩ := divideBank.quotient_changes input w v hv hw (da 1) (da 2) (db 2) hf
  have hq' : u 81 = v a / v b := hq
  have hr' : u 82 = v a % v b := hr
  let p := Function.update u q (u 81)
  let z := Function.update p rt (p 82)
  have h₀ : q ≠ 82 := dq 1
  have hp := updates_fit hu q _ (hu 81)
  have hz := updates_fit hp rt _ (hp 82)
  refine ⟨z,hz,?_,?_,?_,?_,he.seq ((cp_changes input w u q 81).seq (cp_changes input w p rt 82))⟩
  · simp [z,p,hqr,hq']
  · simp [z,p,Ne.symm h₀,hr']
  · have hqf : q ≠ 92 := dq 3
    have hrf : rt ≠ 92 := dr 3
    exact (by simpa [z,p,Ne.symm hqf,Ne.symm hrf] using hf')
  · intro j h h' h''
    simp [z,p,h',h'',hKeep j h]

def powerSlots (dst : Slot) : Fin 6 → Slot := ![dst,84,85,87,88,90]

theorem pow_changes (input : Tape) (w : ℕ) (v : Values 96) (hv : Fits v w) (hw : 0 < w)
    {i a b : Slot} (hi : Function.Injective (powerSlots i)) (ha : a ≠ 84) (hb : b ≠ 85) (hb' : b ≠ 84)
    (hf : v a^v b < 2^w) :
    ∃ z : Values 96, Fits z w ∧ z i = v a^v b ∧
      (∀ j, (∀ k, j ≠ powerSlots i k) → z j = v j) ∧ Changes (pow i a b) input w v [] z :=
  (⟨powerSlots i,hi⟩ : Exponent 96).exponent_changes input w v hv hw ha hb hb' hf

theorem ordered_transition (M : LogGraph.Machine q a) (s : Fin q) (b : LogGraph.InputSymbol)
    (c : Fin a) (i : LogGraph.Instruction q a) : (s,b,c,i) ∈ transitions M ↔ i ∈ M.transition s b c := by
  unfold transitions
  obtain ⟨t,z,d,e⟩ := i
  have hB : b ∈ symbols := by cases b <;> simp [symbols]
  have hD : d ∈ motions := by cases d <;> simp [motions]
  have hE : e ∈ motions := by cases e <;> simp [motions]
  simp only [List.mem_bind,List.mem_filter,List.mem_map,Prod.mk.injEq,LogGraph.Instruction.mk.injEq,
    List.mem_finRange,decide_eq_true_eq,true_and]
  constructor
  · rintro ⟨s',b',_,c',⟨t',z',d',_,e',_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,h⟩
    exact h
  · intro h
    exact ⟨s,b,hB,c,⟨t,z,d,hD,e,hE,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,h⟩

end Grid.Closed.Graph
