import PathTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {d h v : I → ℕ} {p : ∀ i, ForwardMatch (portWidth (d i))}

theorem MatchTime.pathSend (g : MatchTime x p)
    (depth : WordTime x (fun i => marks (d i))) (height : WordTime x (fun i => marks (h i)))
    (path : WordTime x (fun i => marks (v i))) (lt : ∀ i, h i < d i)
    {b : I → Bool} (flag : ValueTime x (fun _ => Numbering.bool) b) :
    MapTime x (fun i => Numbering.fin (portWidth (h i))) (fun _ => Numbering.fin 4)
      (fun i => (p i).network.send (h i) (v i) (b i)) := by
  have above := height.add (WordTime.fixed x (marks 1))
  have s := g.atPath depth above path lt
  have size : WordTime x (fun i => marks (portWidth (d i))) := g.size
  exact s.sendCode (m := fun i => portWidth (h i)) flag
    (size.portBelow height (fun i => (lt i).le))

#print axioms MatchTime.pathSend

end Andreev.Bit
