import Grid.ClosedFrameSemantics

namespace Grid.Closed.Code
open Code

theorem Eval.seq_right {a b c : Code r} {s t u : Store r} {x y : List Bool}
    (h : Eval (a ≫ₛ b) s x t) (k : Eval c t y u) :
    Eval (a ≫ₛ b ≫ₛ c) s (x++y) u := by
  cases h with
  | seq ha hb => simpa only [List.append_assoc] using ha.seq (hb.seq k)

end Grid.Closed.Code
