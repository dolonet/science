import PortTests

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n m : I → ℕ} {p : ∀ i, ForwardMatch (n i)}

theorem MatchTime.sendCode (h : MatchTime x p) {b : I → Bool}
    (flag : ValueTime x (fun _ => Numbering.bool) b)
    (sz : SizeTime x (fun i => Numbering.fin (m i))) :
    MapTime x (fun i => Numbering.fin (m i)) (fun _ => Numbering.fin 4)
      (fun i a => (p i).sendCode (b i) a) := by
  classical
  refine MapTime.build _ sz (SizeTime.constFin 4) ?_
  intro J B _ y s a env arg
  have g := h.pull s env
  have f := flag.pull s env
  have left := (WordTime.fixed y (marks 2)).mul
    (show WordTime y (fun j => marks (a j).val) from arg)
  have right := left.add (WordTime.fixed y (marks 1))
  have code (c : Fin 4) : ValueTime y (fun _ => Numbering.fin 4) (fun _ => c) :=
    WordTime.fixed y (marks c.val)
  exact ValueTime.iteProp (g.sends f left) (code 1)
    (ValueTime.iteProp (g.sends f right) (code 2) (code 0))

theorem MatchTime.returnCode (h : MatchTime x p) :
    MapTime x (fun i => Numbering.fin (n i)) (fun _ => Numbering.fin 4)
      (fun i => (p i).returnCode) := by
  classical
  refine MapTime.build _ h.size (SizeTime.constFin 4) ?_
  intro J B _ y s a env arg
  have g := h.pull s env
  have code (c : Fin 4) : ValueTime y (fun _ => Numbering.fin 4) (fun _ => c) :=
    WordTime.fixed y (marks c.val)
  exact ValueTime.iteProp (g.localEdge arg) (code 1)
    (ValueTime.iteProp (g.receives false arg) (code 2)
      (ValueTime.iteProp (g.receives true arg) (code 3) (code 0)))

#print axioms MatchTime.sendCode
#print axioms MatchTime.returnCode

end Andreev.Bit
