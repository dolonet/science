import MatchTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n : I → ℕ} {p : ∀ i, ForwardMatch (n i)}

theorem MatchTime.conflicts (h : MatchTime x p) :
    ConflictTime x (fun i => edgeOrder (n i)) (fun i => (p i).conflict) := by
  have edges := h.size.prod h.size
  refine TestTime.build _ (SizeTime.flag.prod (edges.prod edges)) ?_
  intro J B _ y s t env arg
  have g := h.pull s env
  have es := edges.pull s env
  have flag := (arg.fst (es.prod es)).toSymbol
  have a := (arg.snd (es.prod es)).fst es
  have b := (arg.snd (es.prod es)).snd es
  have src := WordTime.ofDecide ((a.fst g.size).pairIndex.equal (b.fst g.size).pairIndex)
  have dst := WordTime.ofDecide ((a.snd g.size).pairIndex.equal (b.snd g.size).pairIndex)
  refine (g.cross a).truthAnd ((g.cross b).truthAnd ((a.eq b).truthNot.truthAnd ?_))
  refine (flag.cond dst src).congr (fun _ => rfl) ?_
  intro j
  cases h : (t j).1 <;> simp only [h, Bool.false_eq_true, if_false, if_true]

theorem MatchTime.request (h : MatchTime x p) {b : I → Bool}
    (flag : ValueTime x (fun _ => Numbering.bool) b) :
    TestTime x (fun i => edgeOrder (n i))
      (fun i a => (p i).request (b i) a.1 a.2) := by
  have edges := h.size.prod h.size
  have colors := h.conflicts.colors edges
  refine TestTime.build _ edges ?_
  intro J B _ y s t env arg
  exact ((h.pull s env).cross arg).truthAnd
    (((colors.pull s env).apply SizeTime.flag arg).eq (flag.pull s env))

#print axioms MatchTime.conflicts
#print axioms MatchTime.request

end Andreev.Bit
