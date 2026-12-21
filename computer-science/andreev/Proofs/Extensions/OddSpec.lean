import OddReadable
import OddClock
import GridInverse

namespace Andreev.OddPack

open Andreev.Bit Andreev.Network Andreev.Two Andreev.Projection DG29.TraceControls

variable {F K Y : Type} [Field F] [Field K] [Algebra F K] [DecidableEq K]
  {s d n m k : ℕ} {T : Finset K}

structure TableSpec (big : 2*s < 2^d) (C : RawCircuit n m) (hm : m ≤ s) (hn : n ≤ s)
    (S : RowSystem F K (Place s d) Y (Fin s) (PackSite d) T)
    (Z : Finset K) (t : ReadableTable K k C.accepted) : Prop where
  matrix : t.matrix = (fun r y => truthBit (y ∈ paddedRow T Z
    (localLists S id (checkLocal big (writePanel (compileBits d C hm)))) r))
  addr : t.address = dataAddress S hn
  one : ∀ i b, t.symbols i b = {label S hn Z i b}
  back : ∀ x (U : Poly K (spanSize s d)), S.polyAuxiliary U.val = 0 →
    S.polyFirst U.val = initial (writePanel (compileBits d C hm)) (extend s x.val) →
    (t.equiv.symm x).val.val = rootProduct Z * U.val

theorem TableSpec.create {p : ℕ} [CharP F p] [DecidableEq F] (g : Layout F p s d)
    (big : 2*s < 2^d) (C : RawCircuit n m) (hm : m ≤ s) (hn : n ≤ s)
    (S : RowSystem F K (Place s d) Y (Fin s) (PackSite d) T)
    (ht : S.TransferProperty (spanSize s d) g.reads)
    (Z : Finset K) (hd : Disjoint T Z) (hk : Z.card + spanSize s d = k + 1) :
    ∃ t : ReadableTable K k C.accepted, TableSpec big C hm hn S Z t := by
  obtain ⟨t,M,a,v,b⟩ := g.readable big C hm hn S ht Z hd hk
  exact ⟨t,M,a,v,b⟩

#print axioms TableSpec
#print axioms TableSpec.create

end Andreev.OddPack
