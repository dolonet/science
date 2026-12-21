import SingleTime
import OrderBound

namespace Andreev.Bit

open Andreev.Network Andreev.Projection

/-- Row-major membership bits for one input label. -/
noncomputable def singleLabels {K : Type} [Field K] {n k : ℕ}
    {P : (Fin n → Bool) → Prop} (z : Numbering K) (t : ReadableTable K k P)
    (b : Bool) : List Bool :=
  List.ofFn fun j : Fin (n * z.size) =>
    let e := finProdFinEquiv.symm j
    truthBit (z.elem e.2 ∈ t.symbols e.1 b)

/-- Matrix, numeric addresses, and both label lists in the supplied numbering. -/
noncomputable def singleOutput {K : Type} [Field K] {n k : ℕ}
    {P : (Fin n → Bool) → Prop} (z : Numbering K) (t : ReadableTable K k P) :=
  wordPair (List.ofFn (entries z.elem t))
    (wordPair (numericTable (fun j => z.rank (t.address j)))
      (wordPair (singleLabels z t false) (singleLabels z t true)))

variable {I : Type*} {A : Type} {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {z : ∀ i, Numbering (K i)}
  {n k : I → ℕ} {acc : ∀ i, (Fin (n i) → Bool) → Prop}
  {t : ∀ i, ReadableTable (K i) (k i) (acc i)}

structure SingleCost (x : I → List A) (z : ∀ i, Numbering (K i))
    (t : ∀ i, ReadableTable (K i) (k i) (acc i)) : Prop where
  table : OrderTime (fun i => (z i).size) x (fun i => singleOutput (z i) (t i))
  forward : OrderTime (fun e : SingleAccept acc => (z e.1).size)
    (fun e => wordPair (x e.1) (List.ofFn e.2.val))
    (fun e => bitTape (z e.1).elem (forwardPoly (t e.1) e.2))
  inverse : OrderTime (fun e : SingleFit t => (z e.1).size)
    (fun e => wordPair (x e.1) (bitTape (z e.1).elem e.2.val))
    (fun e => List.ofFn ((t e.1).equiv e.2).val)

variable [Fintype A]

theorem SingleTime.write (h : SingleTime x z t) :
    WordTime x (fun i => singleOutput (z i) (t i)) := by
  have cells : WordTime x (fun i => List.ofFn (entries (z i).elem (t i))) :=
    TestTime.toBools (e := fun i => (z i).prod (z i))
      (a := fun i e => (t i).matrix e.1 e.2) h.output.cells
  have addr : WordTime x (fun i => numericTable (fun j => (z i).rank ((t i).address j))) :=
    h.output.addr
  have labels (b : Bool) : WordTime x (fun i => singleLabels (z i) (t i) b) :=
    h.output.labels b
  exact cells.pair (addr.pair ((labels false).pair (labels true)))

theorem SingleTime.cost (h : SingleTime x z t) (field : FieldTime x z)
    (count : WordTime x (fun i => marks (n i))) (cap : WordTime x (fun i => marks (k i)))
    (hn : ∀ i, n i ≤ (z i).size) (hk : ∀ i, k i < (z i).size)
    {c : ℕ} (len : ∀ i, (x i).length ≤ c * (z i).size ^ 2) : SingleCost x z t := by
  refine ⟨h.write.orderTime c len, h.forward.orderTime (c + 1) ?_,
    (h.inverse field count cap).orderTime (c + 1) ?_⟩
  · intro e
    rw [wordPair_length, List.length_ofFn, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (len e.1) ((hn e.1).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  · intro e
    rw [wordPair_length, bitTape_length, Nat.add_mul c 1, Nat.one_mul]
    apply Nat.add_le_add (len e.1)
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (hk e.1)

#print axioms singleLabels
#print axioms singleOutput
#print axioms SingleCost
#print axioms SingleTime.write
#print axioms SingleTime.cost

end Andreev.Bit
