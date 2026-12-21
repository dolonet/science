import GridInput
import GridInverse
import SymbolNumber

namespace Andreev.Bit

open Andreev.Projection DG285.Membership.FieldInput

namespace GridInput

noncomputable def labels (i : GridInput) (w : i.Table) (b : Bool) : List Bool :=
  List.ofFn (fun j : Fin (i.n * Q i.f) =>
    let t := finProdFinEquiv.symm j
    truthBit (i.number.elem t.2 ∈ w.symbols t.1 b))

noncomputable def output (i : GridInput) (w : i.Table) :=
  wordPair (List.ofFn (entries i.number.elem w))
    (wordPair (numericTable (fun j => i.number.rank (w.address j)))
      (wordPair (i.labels w false) (i.labels w true)))

abbrev Accepted := (i : GridInput) × {b // i.c.accepted b}

abbrev Fits (w : ∀ i : GridInput, i.Table) :=
  (i : GridInput) × {p : BoundedPolynomial (AdjoinRoot i.f) i.k //
      ∀ a, (w i).matrix a (p.val.eval a) = true}

structure Cost (w : ∀ i : GridInput, i.Table) : Prop where
  table : OrderTime (fun i => Q i.f) word (fun i => i.output (w i))
  forward : OrderTime (fun e : Accepted => Q e.1.f)
    (fun e => wordPair e.1.word (List.ofFn e.2.val))
    (fun e => bitTape e.1.number.elem (forwardPoly (w e.1) e.2))
  inverse : OrderTime (fun e : Fits w => Q e.1.f)
    (fun e => wordPair e.1.word (bitTape e.1.number.elem e.2.val))
    (fun e => List.ofFn ((w e.1).equiv e.2).val)

theorem write {w : ∀ i : GridInput, i.Table} (h : GridOutputTime word number w) :
    WordTime word (fun i => i.output (w i)) := by
  have cells : WordTime word (fun i => List.ofFn (entries i.number.elem (w i))) :=
    TestTime.toBools (e := fun i : GridInput => i.number.prod i.number) (a := fun i e => (w i).matrix e.1 e.2) h.cells
  have addr : WordTime word (fun i => numericTable (fun j => i.number.rank ((w i).address j))) :=
    h.addr
  have lists (b : Bool) : WordTime word (fun i => i.labels (w i) b) := h.labels b
  exact cells.pair (addr.pair ((lists false).pair (lists true)))

theorem read {w : ∀ i : GridInput, i.Table} (h : GridOutputTime word number w) :
    WordTime (fun e : Fits w => wordPair e.1.word (bitTape e.1.number.elem e.2.val))
      (fun e => List.ofFn ((w e.1).equiv e.2).val) := by
  let data := fun e : Fits w => wordPair e.1.word (bitTape e.1.number.elem e.2.val)
  have env := (WordTime.self data).left
  let r := fun e : Fits w => e.1
  have outputTime : GridOutputTime data (fun e => (r e).number) (fun e => w (r e)) :=
    ⟨h.cells.pull r env, h.addr.pull r env, fun b => (h.labels b).pull r env⟩
  exact outputTime.inverse (field_time.pull r env)
    (Andreev.Unroll.circuitWord_inputCount_time (gates.pull r env).word)
    env.right.right.right.right.left (fun e => e.2) (WordTime.self data).right

end GridInput

#print axioms GridInput.Cost
#print axioms GridInput.write
#print axioms GridInput.read

end Andreev.Bit
