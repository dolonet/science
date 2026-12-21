import ProgramTime
import BlockEval
import TruthBlocks

namespace Andreev.Unroll

open Andreev.Bit Andreev.Network DG285.Grid

variable {I J : Type*} {A X Y : Type} [Fintype X] [Fintype Y]
  {x : I → List X} {y : J → List Y} {n r : I → ℕ} {g : ℕ}
  {p : ∀ i, Program A (n i) (r i)}
  (B : Library A g) (hg : 0 < g)

theorem emit_time [Fintype A] [DecidableEq A] (h : ProgramTime x p) (f : J → I)
    (env : WordTime y (fun k => x (f k))) (v : ∀ k, Fin (total (n (f k)) g (r (f k))))
    (idx : WordTime y (fun k => marks (v k).val)) :
    WordTime y (fun k => gateWord (total (n (f k)) g (r (f k)) - 1)
      (emit B hg (p (f k)) (v k))) := by
  have hn := env.trans (h.inputs.reindex f)
  have gs := WordTime.fixed y (marks g)
  have out := (total_time hn gs (env.trans (h.size.reindex f))).sub (WordTime.fixed y (marks 1))
  refine (hn.lt idx).cases ?_ ?_
  · let K := {k : J // decide (n (f k) < (v k).val) = true}
    let s (k : K) := k.val
    have le (k : K) : n (f (s k)) < (v (s k)).val := of_decide_eq_true k.property
    let t (k : K) : Fin (r (f (s k))) := ⟨_,whichBlock_lt hg (le k) (v (s k)).isLt⟩
    let i (k : K) : Fin g := ⟨withinBlock (n (f (s k))) g (v (s k)).val,Nat.mod_lt _ hg⟩
    have ht : WordTime (fun k => y (s k)) (fun k => marks (t k).val) :=
      (whichBlock_time hn gs idx).reindex s
    have hi : WordTime (fun k => y (s k)) (fun k => [i k]) :=
      finSymbol_time ((withinBlock_time hn gs idx).reindex s)
    obtain ⟨tables,ports⟩ := h.query (fun k => f (s k)) (env.reindex s) t ht
    have e (k : K) : (v (s k)).val = atGate (n (f (s k))) g (t k).val (i k).val :=
      recover_address g (le k)
    refine (block_gate_time B hg _ i (fun k => (p (f (s k))).ports (t k))
      e (hn.reindex s) ht (out.reindex s) ports tables hi).congr (fun _ => rfl) ?_
    intro k
    rw [emit_gate B hg _ _ (t k) (i k) (e k)]
  · let K := {k : J // decide (n (f k) < (v k).val) = false}
    let s (k : K) := k.val
    have le (k : K) : (v (s k)).val ≤ n (f (s k)) :=
      Nat.le_of_not_gt (of_decide_eq_false k.property)
    let tag := ((idx.lt hn).reindex s).trans
      (WordTime.symbol _ (fun b => [if b then (Sum.inl () : GateTag) else .inr (.inl false)]))
    refine (tag.pair ((out.reindex s).pair (out.reindex s))).congr (fun _ => rfl) ?_
    intro k
    rcases (le k).lt_or_eq with e|e
    · dsimp only [s] at e ⊢
      simp [gateWord,emit,e,gateTag,pinLeft,pinRight]
    · dsimp only [s] at e ⊢
      simp [gateWord,emit,e,gateTag,pinLeft,pinRight]

theorem compile_time [Fintype A] (h : ProgramTime x p) :
    WordTime x (fun i => circuitWord (compile B hg (p i))) := by
  classical
  have count := total_time h.inputs (WordTime.fixed x (marks g)) h.size
  have out := count.sub (WordTime.fixed x (marks 1))
  let J := (i : I) × Fin (total (n i) g (r i))
  let env (k : J) := x k.1
  let idx (k : J) := marks k.2.val
  have gates := emit_time B hg h Sigma.fst (WordTime.fst env idx) Sigma.snd
    (WordTime.snd env idx)
  refine circuitWord_time _ h.inputs count out gates.left ?_ ?_ ?_
  · refine gates.right.left.congr (fun _ => rfl) ?_
    intro k
    exact congrArg marks (pinLeft_eq (compile B hg (p k.1)) k.2)
  · refine gates.right.right.congr (fun _ => rfl) ?_
    intro k
    exact congrArg marks (pinRight_eq (compile B hg (p k.1)) k.2)
  · exact WordTime.snd (fun k : (i : I) × Fin (n i) => x k.1) (fun k => marks k.2.val)

/-- A single circuit generator for a uniformly described family of
bounded-arity programs. Only the original input bits are free. -/
theorem program_circuits [Fintype A] (h : ProgramTime x p) (hr : ∀ i, 0 < r i) :
    ∃ (s : I → ℕ) (c : ∀ i, RawCircuit (n i) (s i)),
      WordTime x (fun i => circuitWord (c i)) ∧
      ∀ i b, ∃ z, (p i).Agrees b z ∧ (c i).eval b (c i).output = z (r i - 1) := by
  obtain ⟨len,lib,pos,ok⟩ := truthBlocks A
  exact ⟨fun i => total (n i) len (r i),fun i => compile lib pos (p i),
    compile_time lib pos h,fun i b => compile_eval lib pos ok (p i) (hr i) b⟩

#print axioms emit_time
#print axioms compile_time
#print axioms program_circuits

end Andreev.Unroll
