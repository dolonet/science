import PathTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {d h v : I → ℕ} {p : ∀ i, ForwardMatch (portWidth (d i))}

private theorem chooseReturn {n : ℕ} (a : ForwardMatch (portWidth n)) (k w : ℕ) :
    (if decide (k = 0) then numericTable (a.atPath 0 w).leafCode
     else numericTable (a.atPath k w).returnCode) =
      numericTable (a.network.ret k w) := by
  cases k <;> rfl

theorem MatchTime.pathReturn (g : MatchTime x p)
    (depth : WordTime x (fun i => marks (d i))) (height : WordTime x (fun i => marks (h i)))
    (path : WordTime x (fun i => marks (v i))) (le : ∀ i, h i ≤ d i) :
    MapTime x (fun i => Numbering.fin (portWidth (h i))) (fun _ => Numbering.fin 4)
      (fun i => (p i).network.ret (h i) (v i)) := by
  have zero := WordTime.fixed x (marks 0)
  have leaf := (g.atPath depth zero path (fun _ => Nat.zero_le _)).leafCode
  have node := (g.atPath depth height path le).returnCode
  refine ((height.equal zero).cond leaf node).congr (fun _ => rfl) ?_
  exact fun i => chooseReturn (p i) (h i) (v i)

#print axioms MatchTime.pathReturn

end Andreev.Bit
