import DirectLists
import PadPolynomials

namespace Andreev.Two

open Andreev.Projection DG29.TraceControls

/-- After padding, the inverse multiplies the transfer polynomial by the root product,
and the forward map removes that factor at each site before taking its first reading. -/
theorem direct_pass {F K X Y D R : Type} [Field F] [Field K] [Algebra F K] [DecidableEq K]
    {T : Finset K} (S : RowSystem F K X Y D R T) (P : X → F → F → Prop)
    {l : ℕ} {M : (X → F) →ₗ[F] (X → F)} (ht : S.TransferProperty l M)
    (Z : Finset K) (hd : Disjoint T Z) {k : ℕ} (hl : 0 < l) (hk : Z.card + l = k+1) :
    ∃ g : {V : BoundedPolynomial K k // ∀ r, V.val.eval r ∈
        Andreev.paddedRow T Z (localLists S id P) r} ≃ {v : X → F // ∀ a, P a (v a) (M v a)},
      (∀ v (U : Poly K l), S.polyAuxiliary U.val = 0 → S.polyFirst U.val = v.val →
        (g.symm v).val.val = Andreev.rootProduct Z * U.val) ∧
      (∀ V a, (g V).val a = (S.readings a (V.val.val.eval (S.siteAddress a) /
        (Andreev.rootProduct Z).eval (S.siteAddress a))).1) := by
  obtain ⟨read, hfirst, _⟩ := direct_local S P ht
  obtain ⟨pad, hpad, heval⟩ := pad_below T Z (localLists S id P) hd hl hk
  refine ⟨pad.symm.trans read, ?_, ?_⟩
  · intro v U haux hU
    obtain ⟨W, _, _, hsecond, hunique⟩ := ht v.val
    have hsecondU : S.polySecond U.val = M v.val := by
      rw [hunique U haux hU, hsecond]
    have hlocal : ∀ a, P a (S.polyFirst U.val a) (S.polySecond U.val a) := by
      rw [hU, hsecondU]
      exact v.property
    have hpass := (pass_local S id P U.val.eval).mpr
      ⟨hlocal, fun y => congrFun haux y⟩
    have hread : read ⟨U, hpass⟩ = v := Subtype.ext ((hfirst _).trans hU)
    have hrecover : read.symm v = ⟨U, hpass⟩ := read.injective (by simpa using hread.symm)
    change (pad (read.symm v)).val.val = _
    rw [hrecover, hpad]
  · intro V a
    have hsite : S.siteAddress a ∈ T := (S.address (.inl a)).property
    have hevalV := heval (pad.symm V) (S.siteAddress a) hsite
    rw [pad.apply_symm_apply] at hevalV
    change (read (pad.symm V)).val a = _
    rw [hfirst, hevalV]
    rfl

#print axioms Andreev.Two.direct_pass

end Andreev.Two
