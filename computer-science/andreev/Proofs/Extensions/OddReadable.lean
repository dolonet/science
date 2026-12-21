import OddPadded
import OddLabel
import FromSingleton

namespace Andreev.OddPack

open Andreev.Network Andreev.Bit Andreev.Two Andreev.Projection DG29.TraceControls

variable {F K Y : Type} [Field F] [Field K] [Algebra F K] [DecidableEq K]
  {s d p n m k : ℕ} [CharP F p] [DecidableEq F] {T : Finset K}

theorem Layout.readable (g : Layout F p s d) (big : 2*s < 2^d)
    (C : RawCircuit n m) (hm : m ≤ s) (hn : n ≤ s)
    (S : RowSystem F K (Place s d) Y (Fin s) (PackSite d) T)
    (ht : S.TransferProperty (spanSize s d) g.reads)
    (Z : Finset K) (hd : Disjoint T Z) (hk : Z.card + spanSize s d = k + 1) :
    let w := writePanel (compileBits d C hm)
    let L := Andreev.paddedRow T Z (localLists S id (checkLocal big w))
    ∃ t : ReadableTable K k C.accepted,
      t.matrix = (fun r y => truthBit (y ∈ L r)) ∧ t.address = dataAddress S hn ∧
      (∀ i b, t.symbols i b = {label S hn Z i b}) ∧
      ∀ x (U : Poly K (spanSize s d)), S.polyAuxiliary U.val = 0 →
        S.polyFirst U.val = initial w (extend s x.val) →
        (t.equiv.symm x).val.val = Andreev.rootProduct Z * U.val := by
  intro w L
  obtain ⟨e,inv,read⟩ := g.padded big C hm hn S ht Z hd hk
  have lab := label_spec S hn big w Z hd
  have decode (V : {V : BoundedPolynomial K k // ∀ r, V.val.eval r ∈ L r}) (i : Fin n) :
      V.val.val.eval (dataAddress S hn i) = label S hn Z i ((e V).val i) := by
    rw [read]
    exact (lab i).2.2 _ (V.property _)
  obtain ⟨t,M,a,v,back⟩ := from_singleton L (dataAddress S hn) (label S hn Z)
    (fun i => (lab i).1) (fun i => (lab i).2.1) e decode
  refine ⟨t,M,a,v,?_⟩
  intro x U aux first
  rw [back,inv x U aux first]

#print axioms Layout.readable

end Andreev.OddPack
