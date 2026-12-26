import Grid.ClosedCircuitLayout

/-! Read back arithmetic and quotient/remainder commands in the gate
writer, ignoring only the fixed auxiliary tapes of the two operators. -/
namespace Grid.Closed.Circuit
open Code Macro Register TimeCircuit CircuitRun Complexity.CookTableau
open Graph (Slot Assign MainEq mathScratch freshDivide)

abbrev scratch : List Slot := [81,82,83,84,85,87,88,90,92,93,94]

def EqView (v u : Values 96) : Prop := ∀ j, j ∉ scratch → v j = u j

inductive GateWord where
  | arithmetic (x : Assign)
  | division (quot rem left right : Slot)

namespace GateWord

def addresses : GateWord → List Slot
  | .arithmetic x => x.addresses
  | .division d e a b => [d,e,a,b]

def distinct : GateWord → Prop
  | .arithmetic _ => True
  | .division d e _ _ => d ≠ e

def legal (c : GateWord) := c.distinct ∧ ∀ j ∈ c.addresses, j ∉ scratch

def model (v : Values 96) : GateWord → Values 96
  | .arithmetic a => a.model v
  | .division d e a b => Function.update (Function.update v d (v a/v b)) e (v a%v b)

def bound (w : ℕ) (v : Values 96) : GateWord → Prop
  | .arithmetic a => a.value v < 2^w
  | .division _ _ _ _ => True

def code : GateWord → Graph.Program
  | .arithmetic a => a.command
  | .division d e a b => Graph.div d e a b

theorem arithmetic_safe (a : Assign) (h : ∀ j ∈ a.addresses, j ∉ scratch) : a.safe := by
    intro j hj hm
    exact h j hj ((by decide : ∀ j : Slot, j ∈ mathScratch → j ∈ scratch) j hm)

theorem division_safe (j : Slot) (h : j ∉ scratch) : freshDivide j :=
    (by decide : ∀ j : Slot, j ∉ scratch → ∀ k, j ≠ Graph.divideSlots k) j h

theorem execute_one (src : Tape) (w : ℕ) (hw : 0 < w) (c : GateWord) (v u : Values 96)
      (hv : Fits v w) (hflag : v 92 < 2) (he : EqView v u) (hl : c.legal) (hb : c.bound w u) :
      ∃ z, Fits z w ∧ z 92 < 2 ∧ EqView z (c.model u) ∧ Changes c.code src w v [] z := by
    cases c with
    | arithmetic x =>
      have hs := arithmetic_safe x hl.2
      have hb₀ : x.value v = x.value u := by
        have hx (j) (hj : j ∈ x.addresses) := he j (hl.2 j hj)
        cases x <;> simp only [Assign.value]
        all_goals first
        | rfl
        | exact hx _ (by simp [Assign.addresses])
        | congr 1 <;> exact hx _ (by simp [Assign.addresses])
      have hB : x.value v < 2^w := by rwa [hb₀]
      obtain ⟨z,hz,hzM,hzE⟩ := x.changes src w v hv hw hs hB
      have ht : x.target ≠ 92 := by
        intro h
        have hmem : x.target ∈ x.addresses := by cases x <;> simp [Assign.target,Assign.addresses]
        exact hl.2 _ hmem (by simp [h])
      have flag := (hzM 92 (by decide)).trans (Function.update_noteq (Ne.symm ht) ..)
      refine ⟨z,hz,by rw [flag]; exact hflag,fun j hj => ?_,hzE⟩
      have hjs : j ∉ mathScratch := fun h => hj ((by decide : ∀ j : Slot, j ∈ mathScratch → j ∈ scratch) j h)
      rw [hzM j hjs]
      by_cases hjt : j = x.target
      · subst j; simp [model,Assign.model,hb₀]
      · simpa [model,Assign.model,hjt] using he j hj
    | division q r a b =>
      have hq : q ∉ scratch := hl.2 _ (by simp [addresses])
      have hr : r ∉ scratch := hl.2 _ (by simp [addresses])
      have ha : a ∉ scratch := hl.2 _ (by simp [addresses])
      have hb' : b ∉ scratch := hl.2 _ (by simp [addresses])
      obtain ⟨z,hz,zq,zr,hzF,hzK,hzE⟩ := Graph.div_changes src w v hv hw
        (division_safe q hq) (division_safe r hr) (division_safe a ha) (division_safe b hb') hl.1 hflag
      refine ⟨z,hz,hzF,fun j hj => ?_,hzE⟩
      by_cases H : j = r
      · subst j; simpa [model,he a ha,he b hb'] using zr
      · by_cases H' : j = q
        · subst j; simpa [model,H,he a ha,he b hb'] using zq
        · simpa [model,H,H'] using (hzK j (division_safe j hj) H' H).trans (he j hj)

def codes : List GateWord → Graph.Program
  | [] => .skip
  | [c] => c.code
  | c::d::cs => c.code ≫ₛ codes (d::cs)

def models : List GateWord → Values 96 → Values 96
  | [],v => v
  | c::cs,v => models cs (c.model v)

def fits (w : ℕ) : List GateWord → Values 96 → Prop
  | [],_ => True
  | c::cs,v => c.legal ∧ c.bound w v ∧ fits w cs (c.model v)

theorem execute (src : Tape) (w : ℕ) (hw : 0 < w) (cs : List GateWord) (v u : Values 96)
    (hv : Fits v w) (hf : v 92 < 2) (he : EqView v u) (h : fits w cs u) :
    ∃ z, Fits z w ∧ z 92 < 2 ∧ EqView z (models cs u) ∧ Changes (codes cs) src w v [] z := by
  induction cs generalizing v u with
  | nil => exact ⟨v,hv,hf,he,.skip _⟩
  | cons c cs ih =>
    obtain ⟨a,ha,haF,haM,haE⟩ := execute_one src w hw c v u hv hf he h.1 h.2.1
    cases cs with
    | nil => exact ⟨a,ha,haF,haM,haE⟩
    | cons d cs =>
      obtain ⟨z,hz,hzF,hzM,hzE⟩ := ih a (c.model u) ha haF haM h.2.2
      exact ⟨z,hz,hzF,hzM,haE.seq hzE⟩

end GateWord
end Grid.Closed.Circuit
