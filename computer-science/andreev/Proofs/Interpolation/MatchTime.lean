import ForwardMatch

namespace Andreev.Bit

variable {I : Type*} {A : Type} {x : I → List A}
  {n : I → ℕ} {p : ∀ i, ForwardMatch (n i)}

def edgeOrder (k : ℕ) := (Numbering.fin k).prod (Numbering.fin k)

structure MatchTime (x : I → List A) {n : I → ℕ} (p : ∀ i, ForwardMatch (n i)) : Prop where
  size : SizeTime x (fun i => Numbering.fin (n i))
  edges : TestTime x (fun i => edgeOrder (n i)) (fun i a => (p i).link a.1 a.2)

variable [Fintype A]

theorem MatchTime.pull {J : Type*} {B : Type} {y : J → List B} (h : MatchTime x p)
    (s : J → I) (env : WordTime y (fun j => x (s j))) : MatchTime y (fun j => p (s j)) :=
  ⟨h.size.pull s env, h.edges.pull s env⟩

theorem ValueTime.pairIndex {a : ∀ i, Fin (n i)}
    (arg : ValueTime x (fun i => Numbering.fin (n i)) a) :
    WordTime x (fun i => marks ((a i).val / 2)) :=
  WordTime.div (show WordTime x (fun i => marks (a i).val) from arg)
    (WordTime.fixed x (marks 2))

theorem MatchTime.cross (h : MatchTime x p) {a : ∀ i, Fin (n i) × Fin (n i)}
    (arg : ValueTime x (fun i => edgeOrder (n i)) a) :
    WordTime x (fun i => [truthBit ((p i).cross (a i))]) := by
  have eq := (arg.fst h.size).pairIndex.equal (arg.snd h.size).pairIndex
  exact (h.edges.apply arg).truthAnd (WordTime.ofDecide eq).truthNot

#print axioms MatchTime
#print axioms MatchTime.pull
#print axioms ValueTime.pairIndex
#print axioms MatchTime.cross

end Andreev.Bit
