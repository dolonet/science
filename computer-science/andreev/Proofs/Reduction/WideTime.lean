import WideInput

namespace Andreev.Bit.WideInput

open Andreev.Network Andreev.Projection DG285.Membership.FieldInput

variable {I : Type*} {A : Type}

def descriptor (i : WideInput) (w : i.Table) : PresentedRead :=
  ⟨i.a.p, i.a.f, i.a.monic, i.cap, i.a.n, i.a.c.accepted, w, i.below⟩

noncomputable def listBits (i : WideInput) (w : i.Table) (b : Bool) :
    List Bool := List.ofFn (fun j : Fin (i.a.n * Q i.a.f) =>
  let t := finProdFinEquiv.symm j
  truthBit (index i.a.f i.a.monic t.2 ∈ w.symbols t.1 b))

noncomputable def output (i : WideInput) (w : i.Table) :=
  wordPair (List.ofFn (entries (index i.a.f i.a.monic) w))
    (wordPair (numericTable (i.descriptor w).spec.addr)
      (wordPair (i.listBits w false) (i.listBits w true)))

abbrev Accepted (s : I → WideInput) := (i : I) × {b // (s i).a.c.accepted b}

abbrev Fits (s : I → WideInput) (w : ∀ i, (s i).Table) :=
  (i : I) × {f : BoundedPolynomial (AdjoinRoot (s i).a.f) (s i).cap //
    ∀ u, (w i).matrix u (f.val.eval u) = true}

structure Timed (x : I → List A) (s : I → WideInput) (w : ∀ i, (s i).Table) : Prop where
  cells : WordTime x (fun i => List.ofFn (entries (index (s i).a.f (s i).a.monic) (w i)))
  addresses : WordTime x (fun i => numericTable ((s i).descriptor (w i)).spec.addr)
  lists : ∀ b : Bool, WordTime x (fun i => (s i).listBits (w i) b)
  forward : WordTime
    (fun z : Accepted s => wordPair (x z.1) (List.ofFn z.2.val))
    (fun z => bitTape (index (s z.1).a.f (s z.1).a.monic) (forwardPoly (w z.1) z.2))

structure Cost (x : I → List A) (s : I → WideInput) (w : ∀ i, (s i).Table) : Prop where
  table : OrderTime (fun i => Q (s i).a.f) x (fun i => (s i).output (w i))
  forward : OrderTime (fun z : Accepted s => Q (s z.1).a.f)
    (fun z => wordPair (x z.1) (List.ofFn z.2.val))
    (fun z => bitTape (index (s z.1).a.f (s z.1).a.monic) (forwardPoly (w z.1) z.2))
  inverse : OrderTime (fun z : Fits s w => Q (s z.1).a.f)
    (fun z => wordPair (x z.1) (bitTape (index (s z.1).a.f (s z.1).a.monic) z.2.val))
    (fun z => List.ofFn ((w z.1).equiv z.2).val)

#print axioms descriptor
#print axioms Timed
#print axioms Cost

end Andreev.Bit.WideInput
