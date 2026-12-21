import SelectCodes
import MatchChildTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n : I → ℕ} {p : ∀ i, ForwardMatch (n i)}

theorem MatchTime.sends (h : MatchTime x p) {b : I → Bool}
    (flag : ValueTime x (fun _ => Numbering.bool) b)
    {r : I → ℕ} (a : WordTime x (fun i => marks (r i))) :
    WordTime x (fun i => [truthBit (∃ j k, (p i).request (b i) j k ∧ j.val = r i)]) := by
  have edges := h.size.prod h.size
  have tests : TestTime x (fun i => edgeOrder (n i))
      (fun i e => (p i).request (b i) e.1 e.2 ∧ e.1.val = r i) := by
    refine TestTime.build _ edges ?_
    intro J B _ y s e env arg
    have left := arg.fst (h.size.pull s env)
    exact (((h.request flag).pull s env).apply arg).truthAnd
      (WordTime.ofDecide (WordTime.equal left (env.trans (a.reindex s))))
  simpa only [Prod.exists] using tests.any edges

theorem MatchTime.receives (h : MatchTime x p) (b : Bool)
    {a : ∀ i, Fin (n i)} (j : ValueTime x (fun i => Numbering.fin (n i)) a) :
    WordTime x (fun i => [truthBit (∃ u, (p i).request b u (a i))]) := by
  have f : ValueTime x (fun _ => Numbering.bool) (fun _ => b) := WordTime.fixed x _
  refine TestTime.any (TestTime.build _ h.size ?_) h.size
  intro J B _ y s u env arg
  exact ((h.request f).pull s env).apply (arg.pair (j.pull s env) (h.size.pull s env))

theorem MatchTime.localEdge (h : MatchTime x p)
    {a : ∀ i, Fin (n i)} (j : ValueTime x (fun i => Numbering.fin (n i)) a) :
    WordTime x (fun i => [truthBit (∃ u, (p i).link u (a i) ∧ u.val / 2 = (a i).val / 2)]) := by
  refine TestTime.any (TestTime.build _ h.size ?_) h.size
  intro J B _ y s u env arg
  have dest := j.pull s env
  exact ((h.edges.pull s env).apply (arg.pair dest (h.size.pull s env))).truthAnd
    (WordTime.ofDecide (arg.pairIndex.equal dest.pairIndex))

#print axioms MatchTime.sends
#print axioms MatchTime.receives
#print axioms MatchTime.localEdge

end Andreev.Bit
