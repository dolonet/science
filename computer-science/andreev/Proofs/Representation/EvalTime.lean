import NetTime

namespace Andreev.Bit

open Andreev.Unroll Andreev.Network Andreev.Network.Native

private theorem nodePorts_eval {n j : ℕ} (u : DG285.Grid.Node n j)
    (b : Fin n → Bool) (v : Fin j → Bool) :
    let p := nodePorts u id b v
    p.table p.left p.right = DG285.Grid.compute u b v := by
  cases u <;> rfl

/-- State after evaluating the first `r` nodes in circuit order. -/
private def evalPrefix {n m : ℕ} (c : RawCircuit n m) (b : Fin n → Bool)
    (r : ℕ) (k : Fin m) : Bool :=
  if k.val < r then c.eval b k else false

private theorem evalPrefix_step {n m : ℕ} (c : RawCircuit n m) (b : Fin n → Bool)
    (j k : Fin m) :
    let p := sourcePorts c j id b (evalPrefix c b j.val)
    (if k = j then p.table p.left p.right else evalPrefix c b j.val k) =
      evalPrefix c b (j.val + 1) k := by
  dsimp only
  by_cases h : k = j
  · subst k
    simp only [if_pos rfl, evalPrefix, Nat.lt_succ_self]
    rw [sourcePorts, nodePorts_eval, RawCircuit.eval]
    apply congrArg (DG285.Grid.compute (c.node j) b)
    funext p
    have hp : (DG285.Grid.predecessor j p).val < j.val := p.isLt
    exact if_pos hp
  · have hval : k.val ≠ j.val := fun e => h (Fin.ext e)
    have hlt : k.val < j.val + 1 ↔ k.val < j.val := by omega
    simp only [if_neg h, evalPrefix, hlt]

private theorem PortTime.eval {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {p : I → Ports Bool} (h : PortTime x (fun _ => Numbering.bool) p) :
    ValueTime x (fun _ => Numbering.bool) (fun i => (p i).table (p i).left (p i).right) := by
  have table : WordTime x (fun i => [fun u : Bool × Bool => (p i).table u.1 u.2]) :=
    WordTime.assemble (fun u => (h.table u.1 u.2).toSymbol)
  exact ((h.left.toSymbol.two h.right.toSymbol Prod.mk).two table (fun u f => f u)).toValue
    Numbering.bool

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n m : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}

theorem WordTime.circuitEval (h : WordTime x (fun i => circuitWord (C i)))
    {b : ∀ i, Fin (n i) → Bool}
    (hb : MapTime x (fun i => Numbering.fin (n i)) (fun _ => Numbering.bool) b) :
    MapTime x (fun i => Numbering.fin (m i)) (fun _ => Numbering.bool)
      (fun i => (C i).eval (b i)) := by
  have hm := circuitWord_gateCount_time h
  have dm := SizeTime.fin hm
  let g (i : I) := evalPrefix (C i) (b i)
  have initial : MapTime x (fun i => Numbering.fin (m i)) (fun _ => Numbering.bool)
      (fun i => g i 0) := by
    refine MapTime.build _ dm SizeTime.bool ?_
    intro J B _ y s _ _ _
    simpa [g, evalPrefix] using (WordTime.fixed y [] :
      ValueTime y (fun _ => Numbering.bool) (fun _ => false))
  have whole := MapTime.fold dm SizeTime.bool hm g initial (by
    intro J B _ y s j env pos prev
    have dj := dm.pull s env
    have db : SizeTime y (fun _ => Numbering.bool) := SizeTime.bool
    have fixed (v : Bool) : ValueTime y (fun _ => Numbering.bool) (fun _ => v) :=
      WordTime.fixed y (marks (Numbering.bool.rank v).val)
    let p (a : J) := sourcePorts (C (s a)) (j a) id (b (s a)) (g (s a) (j a).val)
    have ports : PortTime y (fun _ => Numbering.bool) p :=
      (env.trans (h.reindex s)).sourcePortsTime pos db fixed (hb.pull s env) prev
    have next := ports.eval
    refine MapTime.build _ dj db ?_
    intro K E _ z t k env' idx
    have old := (prev.pull t env').apply (db.pull t env') idx
    have test := ValueTime.eq idx (env'.trans (pos.reindex t))
    have select := ValueTime.cond test (next.pull t env') old
    refine select.congr (fun _ => rfl) ?_
    intro a
    apply congrArg (fun v => marks (Numbering.bool.rank v).val)
    change (if truthBit (k a = j (t a)) then
      (p (t a)).table (p (t a)).left (p (t a)).right else g (s (t a)) (j (t a)).val (k a)) =
        g (s (t a)) ((j (t a)).val + 1) (k a)
    have step := evalPrefix_step (C (s (t a))) (b (s (t a))) (j (t a)) (k a)
    change (if k a = j (t a) then (p (t a)).table (p (t a)).left (p (t a)).right else
      g (s (t a)) (j (t a)).val (k a)) = _ at step
    simpa only [truthBit_iff] using step)
  convert whole using 1
  funext i k
  exact (if_pos k.isLt).symm

#print axioms WordTime.circuitEval

end Andreev.Bit
