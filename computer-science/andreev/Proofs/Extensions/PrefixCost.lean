import SingleProgram
import SingleCost
import BitPieces

namespace Andreev.Bit

open Andreev.Network

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {z : ∀ i, Numbering (K i)}
  {r n k : I → ℕ} {acc : ∀ i, (Fin (r i + n i) → Bool) → Prop}
  {t : ∀ i, ReadableTable (K i) (k i) (acc i)}

theorem SingleTime.fixPrefix (h : SingleTime x z t) (ks : SizeTime x z)
    (rs : WordTime x (fun i => marks (r i))) (ns : WordTime x (fun i => marks (n i)))
    {σ : ∀ i, Fin (r i) → Bool} (bits : WordTime x (fun i => List.ofFn (σ i))) :
    SingleTime x z (fun i => (t i).programmed (σ i)) := by
  refine ⟨h.programmedOutput ks rs ns bits, ?_⟩
  let E := SingleAccept (fun i a => acc i (Fin.append (σ i) a))
  let full (e : E) : SingleAccept acc :=
    ⟨e.1, Fin.append (σ e.1) e.2.val, e.2.property⟩
  have self := WordTime.self (fun e : E => wordPair (x e.1) (List.ofFn e.2.val))
  have input := WordTime.finAppend (fun e : E => σ e.1) (fun e => e.2.val)
    (self.left.trans (bits.reindex Sigma.fst)) self.right
  exact (self.left.pair input).trans (h.forward.reindex full)

/-- First output the entire table with its switch addresses and labels.
Every subsequent program uses that table and supplies only its bits. -/
theorem SingleTime.prefixCost (h : SingleTime x z t) (field : FieldTime x z)
    (rs : WordTime x (fun i => marks (r i))) (ns : WordTime x (fun i => marks (n i)))
    (cap : WordTime x (fun i => marks (k i)))
    (hn : ∀ i, r i + n i ≤ (z i).size) (hk : ∀ i, k i < (z i).size)
    {c : ℕ} (len : ∀ i, (x i).length ≤ c * (z i).size ^ 2) :
    SingleCost x z t ∧ SingleCost
      (fun a : (i : I) × (Fin (r i) → Bool) => wordPair (x a.1) (List.ofFn a.2))
      (fun a => z a.1) (fun a => (t a.1).programmed a.2) := by
  refine ⟨h.cost field (rs.add ns) cap hn hk len, ?_⟩
  let E := (i : I) × (Fin (r i) → Bool)
  let u : E → I := Sigma.fst
  have self := WordTime.self (fun a : E => wordPair (x a.1) (List.ofFn a.2))
  have env := self.left
  have ops := field.pull u env
  have ndata := env.trans (ns.reindex u)
  have fixed := (h.pull u env).fixPrefix ops.size (env.trans (rs.reindex u))
    ndata (σ := fun a => a.2) self.right
  refine fixed.cost ops ndata (env.trans (cap.reindex u))
    (fun a => (Nat.le_add_left _ _).trans (hn (u a))) (fun a => hk (u a)) (c := c+1) ?_
  intro a
  rw [wordPair_length, List.length_ofFn, Nat.add_mul c 1, Nat.one_mul]
  exact Nat.add_le_add (len a.1) (((Nat.le_add_right _ _).trans (hn a.1)).trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) _))

#print axioms SingleTime.fixPrefix
#print axioms SingleTime.prefixCost

end Andreev.Bit
