import PlainReading

namespace Andreev.Direct

open DG29.TraceControls

variable {F K X Y D R V : Type} [Field F] [Field K] [Algebra F K] {T : Finset K}

noncomputable def rowMark (S : RowSystem F K X Y D R T)
    (label : X → F → F → Option V) (Z : Finset K) (a b : K) : Option V := by
  classical
  exact if h : ∃ i, plainAddress S i = a then
    let w := S.readings h.choose (b / (Andreev.rootProduct Z).eval a)
    label h.choose w.1 w.2
  else none

theorem row_mark (S : RowSystem F K X Y D R T) (label : X → F → F → Option V)
    (Z : Finset K) (i : X) (b : K) :
    rowMark S label Z (plainAddress S i) b =
      let w := S.readings i (b / (Andreev.rootProduct Z).eval (plainAddress S i))
      label i w.1 w.2 := by
  have h : ∃ j, plainAddress S j = plainAddress S i := ⟨i, rfl⟩
  rw [rowMark, dif_pos h]
  rw [(plainAddress S).injective h.choose_spec]

theorem row_unmarked (S : RowSystem F K X Y D R T) (label : X → F → F → Option V)
    (Z : Finset K) (a b : K) (off : ∀ i, plainAddress S i ≠ a) :
    rowMark S label Z a b = none := by
  have h : ¬ ∃ i, plainAddress S i = a := fun ⟨i, hi⟩ => off i hi
  rw [rowMark, dif_neg h]

#print axioms Andreev.Direct.row_mark
#print axioms Andreev.Direct.row_unmarked

end Andreev.Direct
