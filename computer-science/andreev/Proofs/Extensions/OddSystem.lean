import OddEquiv
import DirectLists

namespace Andreev.OddPack

open Andreev.Bit Andreev.Network Andreev.Two DG29.TraceControls

variable {F K Y : Type} [Field F] [Field K] [Algebra F K] {s d p n m : ℕ}
  [CharP F p] [DecidableEq F] {T : Finset K}

theorem Layout.polynomials (g : Layout F p s d) (big : 2*s < 2^d)
    (C : RawCircuit n m) (hm : m ≤ s) (hn : n ≤ s)
    (S : RowSystem F K (Place s d) Y (Fin s) (PackSite d) T)
    (ht : S.TransferProperty (spanSize s d) g.reads) :
    let w := writePanel (compileBits d C hm)
    ∃ e : {Z : Poly K (spanSize s d) //
        ∀ r ∈ T, Z.val.eval r ∈ localLists S id (checkLocal big w) r} ≃ {x // C.accepted x},
      (∀ x, S.polyFirst (e.symm x).val.val = initial w (extend s x.val)) ∧
      ∀ Z i, S.polyFirst Z.val.val (.inl (Fin.castLE hn i)) = (((e Z).val i).toNat : F) := by
  intro w
  obtain ⟨a,ha,_⟩ := direct_local S (checkLocal big w) ht
  obtain ⟨b,hb⟩ := g.compiled big C hm hn
  let e := a.trans b
  have inv (x : {x // C.accepted x}) :
      S.polyFirst (e.symm x).val.val = initial w (extend s x.val) := by
    rw [← ha]
    change (a (a.symm (b.symm x))).val = _
    rw [a.apply_symm_apply,hb]
  refine ⟨e,inv,?_⟩
  intro Z i
  have h := inv (e Z)
  rw [e.symm_apply_apply] at h
  simp only [h,initial,assignment,extend_at]

#print axioms Layout.polynomials

end Andreev.OddPack
