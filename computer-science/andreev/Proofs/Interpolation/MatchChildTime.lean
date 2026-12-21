import ChildMatch
import MatchColors

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n m : I → ℕ} {p : ∀ i, ForwardMatch (n i)}

/-- Computing one color class uses only the matching table, the color
and the child size. -/
theorem MatchTime.child (h : MatchTime x p) {b : I → Bool}
    (flag : ValueTime x (fun _ => Numbering.bool) b)
    (sz : SizeTime x (fun i => Numbering.fin (m i))) :
    MatchTime x (fun i => (p i).child (b i) (m i)) := by
  refine ⟨sz, TestTime.build _ (sz.prod sz) ?_⟩
  intro J B _ y s a env arg
  let good (j : J) (e : Fin (n (s j)) × Fin (n (s j))) :=
    (p (s j)).request (b (s j)) e.1 e.2 ∧
    e.1.val / 2 = (a j).1.val ∧ e.2.val / 2 = (a j).2.val
  have g := h.pull s env
  have sc := sz.pull s env
  have tests : TestTime y (fun j => edgeOrder (n (s j))) good := by
    refine TestTime.build _ (g.size.prod g.size) ?_
    intro L C _ z t e old he
    have size := g.size.pull t old
    have request := ((g.request (flag.pull s env)).pull t old).apply he
    have left := (arg.fst sc).pull t old
    have right := (arg.snd sc).pull t old
    exact request.truthAnd ((WordTime.ofDecide ((he.fst size).pairIndex.equal left)).truthAnd
      (WordTime.ofDecide ((he.snd size).pairIndex.equal right)))
  refine (tests.any (g.size.prod g.size)).congr (fun _ => rfl) ?_
  intro j
  simp only [good, Prod.exists, ForwardMatch.child_link]

#print axioms MatchTime.child

end Andreev.Bit
