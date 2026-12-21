import DirectPass
import DirectRule

namespace Andreev.Bit

open Andreev.Projection DG29.TraceControls Andreev.Two

variable {F K Y : Type} [Field F] [Field K] [Algebra F K] [Algebra Bit F]
  [DecidableEq K] [DecidableEq F] [CharP F 2]
  {m s d l : ℕ} {T : Finset K}
  (S : RowSystem F K (PackPoint s d) Y (Fin s) (PackSite d ⊕ Fin s) T)
  (e : BitFrame F m) (big : 2*s < 2^d) (space : d+12 ≤ m)
  (room : 22 * packSlots d + 5 ≤ m)

/-- The same correspondence handles hardwired circuits and circuits
with part of their inputs chosen by single-bit switches. -/
theorem direct_polynomial (ht : S.TransferProperty l (e.reads (e.embed big space)))
    (u : Compact.Tap s d → Bit) (pin : Fin s → Prop) (b : Fin s → Bit)
    (Z : Finset K) (hd : Disjoint T Z) {k : ℕ} (hl : 0 < l) (hk : Z.card + l = k+1) :
    ∃ g : {V : BoundedPolynomial K k // ∀ r, V.val.eval r ∈
          Andreev.paddedRow T Z (localLists S id (e.DirectRule big room u pin b)) r} ≃
        {x // ((Compact.controls u).program s).accepts big x ∧ MatchesPins pin b x},
      (∀ x (U : Poly K l), S.polyAuxiliary U.val = 0 →
        S.polyFirst U.val = e.packArray x.val (runRecords (Compact.controls u) x.val) →
        (g.symm x).val.val = Andreev.rootProduct Z * U.val) ∧
      (∀ V, (g V).val = dataBits (fun a =>
        (S.readings a (V.val.val.eval (S.siteAddress a) /
          (Andreev.rootProduct Z).eval (S.siteAddress a))).1)) := by
  obtain ⟨p, inv, read⟩ := direct_pass S (e.DirectRule big room u pin b) ht Z hd hl hk
  obtain ⟨g, first, back⟩ := e.direct_equiv big space room u pin b
  refine ⟨p.trans g, ?_, ?_⟩
  · intro x U aux hU
    exact inv (g.symm x) U aux (hU.trans (back x).symm)
  · intro V
    exact (first (p V)).trans (congrArg dataBits (funext (read V)))

#print axioms direct_polynomial

end Andreev.Bit
