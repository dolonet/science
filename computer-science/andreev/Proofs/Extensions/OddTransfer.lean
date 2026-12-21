import OddWeights
import AffineTransfer

namespace Andreev.OddPack

open DG29.TraceControls Andreev.Bit Andreev.Two Andreev.Two.Affine

def spanSize (s d : ℕ) := 2070*(s + 192*2^d)

theorem span_cost (s d : ℕ) :
    spanSize s d = cost (Fintype.card Unit) (Fintype.card (Place s d))
      (Fintype.card (PackSite d)) (Fintype.card Offset) := by
  simp only [Place, Offset, PackSite, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, cost, lengthBound, spanSize]
  ring

theorem span_bound {s d : ℕ} (fit : s ≤ 2^d) : spanSize s d ≤ 399510*2^d := by
  unfold spanSize
  omega

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {s d p : ℕ} [CharP F p]

theorem Layout.rows (g : Layout F p s d) (K : Type) [Field K] [Fintype K] [Algebra F K]
    (card : Fintype.card K = Fintype.card F ^ 2)
    (room : 4*spanSize s d ≤ Fintype.card F) :
    ∃ (T : Finset K) (Y : Type), Finite Y ∧ T.card = 2*spanSize s d ∧
      ∃ S : RowSystem F K (Place s d) Y (Fin s) (PackSite d) T,
        S.site = Equiv.refl _ ∧ S.TransferProperty (spanSize s d) g.reads := by
  obtain ⟨T,Y,hy,ht,make⟩ := affine_readings K card g.embed (block s d) (-2)
    g.neg_two g.separate (mirror g.H) (offset g.H g.T g.θ)
    (Equiv.refl (Fin s ⊕ PackSite d)) (span_cost s d) room
  exact ⟨T,Y,hy,ht,make privateWeight (childWeight g.H)⟩

#print axioms span_cost
#print axioms span_bound
#print axioms Layout.rows

end Andreev.OddPack
