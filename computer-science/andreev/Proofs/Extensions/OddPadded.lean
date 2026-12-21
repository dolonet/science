import OddSystem
import DirectPass

namespace Andreev.OddPack

open Andreev.Network Andreev.Bit Andreev.Two Andreev.Projection DG29.TraceControls

variable {F K Y : Type} [Field F] [Field K] [Algebra F K] [DecidableEq K]
  {s d p n m k : ℕ} [CharP F p] [DecidableEq F] {T : Finset K}

theorem span_pos (s d : ℕ) : 0 < spanSize s d := by
  unfold spanSize
  positivity

theorem Layout.padded (g : Layout F p s d) (big : 2*s < 2^d)
    (C : RawCircuit n m) (hm : m ≤ s) (hn : n ≤ s)
    (S : RowSystem F K (Place s d) Y (Fin s) (PackSite d) T)
    (ht : S.TransferProperty (spanSize s d) g.reads)
    (Z : Finset K) (hd : Disjoint T Z) (hk : Z.card + spanSize s d = k + 1) :
    let w := writePanel (compileBits d C hm)
    let L := Andreev.paddedRow T Z (localLists S id (checkLocal big w))
    ∃ e : {V : BoundedPolynomial K k // ∀ r, V.val.eval r ∈ L r} ≃ {x // C.accepted x},
      (∀ x (U : Poly K (spanSize s d)), S.polyAuxiliary U.val = 0 →
        S.polyFirst U.val = initial w (extend s x.val) →
        (e.symm x).val.val = Andreev.rootProduct Z * U.val) ∧
      ∀ V i, let a : Place s d := .inl (Fin.castLE hn i)
             (e V).val i = truthBit ((S.readings a (V.val.val.eval (S.siteAddress a) /
                (Andreev.rootProduct Z).eval (S.siteAddress a))).1 = 1) := by
  intro w L
  obtain ⟨a,inv,read⟩ := direct_pass S (checkLocal big w) ht Z hd (span_pos s d) hk
  obtain ⟨b,hb⟩ := g.compiled big C hm hn
  refine ⟨a.trans b,?_,?_⟩
  · intro x U aux hU
    exact inv (b.symm x) U aux (hU.trans (hb x).symm)
  · intro V i
    have front := hb (b (a V))
    rw [b.symm_apply_apply] at front
    dsimp only [Equiv.trans_apply]
    rw [← read,front]
    simp only [initial,assignment,extend_at]
    apply Bool.eq_iff_iff.mpr
    rw [truthBit_iff]
    cases (b (a V)).val i <;> simp [Bool.toNat]

#print axioms span_pos
#print axioms Layout.padded

end Andreev.OddPack
