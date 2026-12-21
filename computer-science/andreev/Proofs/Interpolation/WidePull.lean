import WideCost

namespace Andreev.Bit.WideInput

variable {I : Type*} {A B : Type} [Fintype A] [Fintype B]
    {x : I → List A} {y : I → List B} {s : I → WideInput}
    {w : ∀ i, (s i).Table}

theorem Timed.input (t : Timed x s w) (env : WordTime y x) : Timed y s w := by
  refine ⟨env.trans t.cells,env.trans t.addresses,fun b => env.trans (t.lists b),?_⟩
  let arg (z : Accepted s) := wordPair (y z.1) (List.ofFn z.2.val)
  have old := WordTime.self arg
  exact ((old.left.trans (env.reindex Sigma.fst)).pair old.right).trans t.forward

theorem Advised.fromWord (h : Advised s) (env : WordTime x (fun i => (s i).word))
    (length : ∀ i, (x i).length ≤ (s i).word.length) :
    ∃ (U : ∀ i, Finset (AdjoinRoot (s i).a.f)) (w : ∀ i, (s i).Table),
      let y := fun i => withRows (x i) (s i).a.number (U i)
      Timed y s w ∧ Cost y s w := by
  obtain ⟨U,w,t,_⟩ := h.solve
  let mask := fun i => rowMask (s i).a.number (U i)
  have data := WordTime.fst x mask
  have full := (data.trans env).pair (WordTime.snd x mask)
  have time := t.input full
  refine ⟨U,w,time,time.cost (data.trans env) ?_⟩
  intro i
  refine le_trans ?_ ((s i).supplied_length (U i))
  simp only [supplied, withRows, wordPair_length]
  exact Nat.add_le_add_right (length i) _

#print axioms Timed.input
#print axioms Advised.fromWord

end Andreev.Bit.WideInput
