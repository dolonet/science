import SwapTarget
import ReverseTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}

/-- Unpack a block word at a supplied height. The forward encoding is
computed from the bounded reversed block number and the path. -/
theorem LayoutTime.unblock {s d h : I → ℕ} (t : LayoutTime x s d)
    (height : WordTime x (fun i => marks (h i))) (le : ∀ i, h i ≤ d i)
    {w : ∀ i, Fin (2^(d i))} (word : ValueTime x (fun i => Numbering.fin (2^(d i))) w) :
    ValueTime x (fun i => (Numbering.fin (2^(d i-h i))).prod (Numbering.fin (2^(h i))))
      (fun i => (blockEquiv (le i)).symm (w i)) := by
  let v (i : I) := Numbering.fin (2^(d i-h i))
  let a (i : I) := Numbering.fin (2^(h i))
  let wnum (i : I) := Numbering.fin (2^(d i))
  have paths : SizeTime x v := t.width.twoBelow (t.depth.sub height) (fun _ => Nat.sub_le _ _)
  have blocks : SizeTime x a := t.width.twoBelow height le
  have words : SizeTime x wnum := t.blocks
  have encode : MapTime x (fun i => (v i).prod (a i)) wnum
      (fun i z => blockEquiv (le i) z) := by
    refine MapTime.build _ (paths.prod blocks) words ?_
    intro J B _ y r z env arg
    have rpaths := paths.pull r env
    have rblocks := blocks.pull r env
    have path := arg.fst rblocks
    have index := arg.snd rblocks
    have reverse := (env.trans (height.reindex r)).reverseBlock
      (show WordTime y (fun i => marks (z i).2.val) from index) rblocks
    exact (rpaths.mul reverse).add path
  refine encode.preimage (paths.prod blocks) words (fun i => (blockEquiv (le i)).injective) ?_
  simpa only [Equiv.apply_symm_apply] using word

private theorem selectorTest {code : I → Fin 4}
    (t : ValueTime x (fun _ => Numbering.fin 4) code) (c : Fin 4) :
    WordTime x (fun i => [decide (code i = c)]) := by
  have target : ValueTime x (fun _ => Numbering.fin 4) (fun _ => c) :=
    WordTime.fixed x (marks c.val)
  refine (t.eq target).congr (fun _ => rfl) ?_
  intro i
  apply congrArg (fun b => [b])
  exact Bool.eq_iff_iff.mpr (by rw [truthBit_iff, decide_eq_true_eq])

variable {d h v : I → ℕ} {p : ∀ i, ForwardMatch (portWidth (d i))}

/-- Evaluate one compact selector at a timed pair address by reading
the old send/return queries. -/
theorem MatchTime.swapControl (g : MatchTime x p)
    (depth : WordTime x (fun i => marks (d i))) (height : WordTime x (fun i => marks (h i)))
    (path : WordTime x (fun i => marks (v i))) (lt : ∀ i, h i < d i)
    {a : ∀ i, Fin (portWidth (h i))} (pair : ValueTime x (fun i => Numbering.fin (portWidth (h i))) a)
    {k : I → Fin 3} (control : ValueTime x (fun _ => Numbering.fin 3) k) :
    WordTime x (fun i => [Compact.innerControl (p i).compileSwaps (h i) (v i) (a i) (k i)]) := by
  have parentHeight := height.add (WordTime.fixed x (marks 1))
  have four : SizeTime x (fun _ => Numbering.fin 4) := WordTime.fixed x (marks 4)
  have pathSend (b : Bool) : ValueTime x (fun _ => Numbering.fin 4)
      (fun i => (p i).network.send (h i) (v i) b (a i)) :=
    (g.pathSend depth height path lt (WordTime.fixed x _)).apply four pair
  have even : ValueTime x (fun i => Numbering.fin (portWidth (h i+1)))
      (fun i => halfLeft (portWidth_succ (h i)) (a i)) :=
    (WordTime.fixed x (marks 2)).mul pair
  have odd : ValueTime x (fun i => Numbering.fin (portWidth (h i+1)))
      (fun i => halfRight (portWidth_succ (h i)) (a i)) :=
    even.add (WordTime.fixed x (marks 1))
  have pathRet := g.pathReturn depth parentHeight path lt
  have left := pathRet.apply four even
  have right := pathRet.apply four odd
  have lambda : WordTime x
      (fun i => [(p i).compileSwaps.lambda (h i) (v i) (a i)]) := by
    refine ((selectorTest (pathSend false) 2).two (selectorTest (pathSend true) 1) (· || ·)).congr
      (fun _ => rfl) ?_
    intro i
    exact congrArg (fun b => [b])
      (((p i).atPath (h i+1) (v i)).swapLambda_codes (portWidth_succ (h i)) (a i)).symm
  have rho : WordTime x
      (fun i => [(p i).compileSwaps.rho (h i) (v i) (a i)]) := by
    refine ((selectorTest left 3).two (selectorTest right 2) (· || ·)).congr (fun _ => rfl) ?_
    intro i
    exact congrArg (fun b => [b])
      (((p i).atPath (h i+1) (v i)).swapRho_codes (portWidth_succ (h i)) (a i)).symm
  have tau : WordTime x
      (fun i => [(p i).compileSwaps.tau (h i) (v i) (a i)]) := by
    refine (selectorTest right 1).congr (fun _ => rfl) ?_
    intro i
    exact congrArg (fun b => [b])
      (((p i).atPath (h i+1) (v i)).swapTau_code (portWidth_succ (h i)) (a i)).symm
  apply control.toSymbol.finiteCases
  intro j
  fin_cases j
  · exact (lambda.reindex Subtype.val).congr (fun _ => rfl)
      (fun i => by rw [i.property]; rfl)
  · exact (rho.reindex Subtype.val).congr (fun _ => rfl)
      (fun i => by rw [i.property]; rfl)
  · exact (tau.reindex Subtype.val).congr (fun _ => rfl)
      (fun i => by rw [i.property]; rfl)

#print axioms LayoutTime.unblock
#print axioms MatchTime.swapControl

end Andreev.Bit
