import PlainPass
import PlainZeros
import RowProduct
import SimpleImage

namespace Andreev.Direct

open DG29.TraceControls Andreev.Projection

theorem plain_projection {F K X Y D R V I : Type} [Field F] [Field K] [Algebra F K]
    [Fintype K] [Fintype X] [Fintype I] {T : Finset K} {l k : ℕ}
    (S : RowSystem F K X Y D R T) (P : X → F → F → Prop) (label : X → F → F → Option V)
    {M : (X → F) →ₗ[F] (X → F)} (h : S.TransferProperty l M)
    (card : T.card = 2*l) (hl : 0 < l) (low : l ≤ k+1) (high : k+l+1 ≤ Fintype.card K)
    (e : I ≃ {f : X → F // acceptedRows P M f}) (B : Type) [Field B] :
    SimpleProjection B (nisanWigderson K B k)
      (∑ i, ∏ a, simpleWeight B (label a ((e i).val a) (M (e i).val a))) := by
  classical
  obtain ⟨Z,hz,sz⟩ := plain_zeros T card low high
  obtain ⟨g,read⟩ := plain_pass S P h Z hz hl sz
  let b := e.trans g.symm
  have proj := simple_image B k (Andreev.paddedRow T Z (plainRows S P))
    (rowMark S label Z) b
  refine Eq.mp (congrArg (SimpleProjection B (nisanWigderson K B k)) ?_) proj
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : g (b i) = e i := g.apply_symm_apply _
  exact row_product S label Z (simpleWeight B) rfl (fun a => (b i).val.val.eval a)
    (e i).val (M (e i).val) (fun j => (read (b i) j).trans (by rw [hi]))

#print axioms plain_projection

end Andreev.Direct
