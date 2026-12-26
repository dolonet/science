import Grid.ClosedFrameSemantics

/-! Composition for consecutive silent instructions. The assignment
semantics records the exact sequence of bits from its continuation. -/
namespace Grid.Closed.Code
open Code

theorem Eval.seq_empty {p q : Code r} {s u : Store r} (h : Eval (p ≫ₛ q) s [] u) :
    ∃ t, Eval p s [] t ∧ Eval q t [] u := by
  generalize he : ([] : List Bool) = out at h
  cases h with
  | seq hp hq =>
    rw [← he]
    obtain ⟨hl,hr⟩ := List.append_eq_nil.mp he.symm
    exact ⟨_,hl ▸ hp,hr ▸ hq⟩

end Grid.Closed.Code
