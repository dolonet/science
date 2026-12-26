import Grid.ClosedArithmeticScript

/-! Composition of the verified arithmetic commands. The continuation
is also closed code and is fed only the machine's produced store. -/
namespace Grid.Closed.Graph
open Register Code
namespace Assign

def before (l : List Assign) (tail : Program) : Program :=
  match l with
  | [] => tail
  | c::t => c.command ≫ₛ before t tail

def values : List Assign → Values 96 → Values 96
  | [],v => v
  | c::t,v => values t (c.model v)

def fitsScript (w : ℕ) : List Assign → Values 96 → Prop
  | [],_ => True
  | c::t,v => c.safe ∧ c.value v < 2^w ∧ fitsScript w t (c.model v)

def executable : List Assign → Program
  | [] => .skip
  | [c] => c.command
  | c::d::t => c.command ≫ₛ executable (d::t)

private theorem update_eq (c : Assign) {v u ref : Values 96} (hs : c.safe)
    (hm : MainEq v ref) (huM : MainEq u (c.model v)) : MainEq u (c.model ref) := by
  intro j hj
  rw [huM j hj]
  by_cases h : j = c.target
  · subst j; simp [model,c.sameValue hs hm]
  · simp [model,h,hm j hj]

theorem execute (input : Tape) (w : ℕ) (hw : 0 < w) (l : List Assign)
    (ref v : Values 96) (hv : Fits v w) (hm : MainEq v ref) (hl : fitsScript w l ref) :
    ∃ z, Fits z w ∧ MainEq z (values l ref) ∧ Changes (executable l) input w v [] z := by
  induction l generalizing ref v with
  | nil => exact ⟨v,hv,hm,.skip _⟩
  | cons c t ih =>
    obtain ⟨hs,hF,ht⟩ := hl
    have H := c.sameValue hs hm
    obtain ⟨u,hu,huM,huE⟩ := c.changes input w v hv hw hs (H ▸ hF)
    have hU := update_eq c hs hm huM
    cases t with
    | nil => exact ⟨u,hu,hU,huE⟩
    | cons d t =>
      obtain ⟨z,hz,hzM,hzE⟩ := ih (c.model ref) u hu hU ht
      exact ⟨z,hz,hzM,huE.seq hzE⟩

theorem finish (input : Tape) (w : ℕ) (hw : 0 < w) (l : List Assign)
    (tail : Program) (Ans : Values 96 → Prop) (out : List Bool) (ref v : Values 96)
    (hv : Fits v w) (hm : MainEq v ref) (hl : fitsScript w l ref)
    (hend : ∀ u, Fits u w → MainEq u (values l ref) →
      ∃ z, Ans z ∧ Changes tail input w u out z) :
    ∃ z, Ans z ∧ Changes (before l tail) input w v out z := by
  induction l generalizing ref v with
  | nil => exact hend v hv hm
  | cons c t ih =>
    obtain ⟨hs,hF,ht⟩ := hl
    have H := c.sameValue hs hm
    obtain ⟨u,hu,huM,huE⟩ := c.changes input w v hv hw hs (H ▸ hF)
    have hU := update_eq c hs hm huM
    obtain ⟨z,hz,hzE⟩ := ih (c.model ref) u hu hU ht hend
    exact ⟨z,hz,huE.seq hzE⟩

end Assign
end Grid.Closed.Graph
