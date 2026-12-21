import LiftMargin

namespace Andreev.Nonprime

noncomputable def tenSize (q : ℕ) := ⌊(q : ℝ)^(3/10 : ℝ)⌋₊

noncomputable def tenGap (q : ℕ) := ⌈(q : ℝ)^(2/3 : ℝ)⌉₊

noncomputable def tenScale (q : ℕ) :=
  ((tenSize q : ℝ)+2) * Real.logb 2 ((tenSize q : ℝ)+2) * Real.logb 2 q

end Andreev.Nonprime
