import PlainProjection
import TourLabels
import CityReadings

namespace Andreev.Direct

open DG29.TraceControls Andreev.Projection Andreev.Bit Andreev.Cuts DG285.HCProjection
open scoped Classical

theorem tour_projection {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
    [CharP F 2] {m d r M k : ℕ} (e : BitFrame F m) (K : Type) [Field K] [Fintype K]
    [Algebra F K] (card : Fintype.card K = Fintype.card F ^ 2)
    (hd : 0 < d) (width : M ≤ 2^d) (size : d^2+1 ≤ 2^r) (marker : d+r+1+3 < m)
    (room : 4 * readLength d ≤ Fintype.card F)
    (low : readLength d ≤ k+1) (high : k+readLength d+1 ≤ Fintype.card K)
    (root : Fin M) (B : Type) [Field B] :
    SimpleProjection B (nisanWigderson K B k) (hamiltonianPolynomial root B) := by
  obtain ⟨p⟩ := route_exists width
  have space : M+1 ≤ Fintype.card F := by
    have positive : 0 < 2^d := by positivity
    have mul := Nat.mul_le_mul_right (2^d) (show 1 ≤ d^2+1 by omega)
    simp only [one_mul] at mul
    unfold readLength at room
    rw [mul_assoc 372] at room
    omega
  let c : Fin (M+1) ↪ F := (Fin.castLEEmb space).trans (Fintype.equivFin F).symm.toEmbedding
  obtain ⟨T,Y,_,ht,read⟩ := city_readings e K card size marker room
  obtain ⟨S,N,pass,out⟩ := read (tourRead hd p) (tour_neighbors hd p)
  obtain ⟨g,hg⟩ := tour_arrays c root hd width p
  have test (f : Place d → F) : tourPass c root hd p f ↔ acceptedRows (tourTest c root hd p) N f := by
    simp only [tourPass,acceptedRows,out]
  let a := g.trans (Equiv.subtypeEquivRight test)
  have hlo : 0 < readLength d := by unfold readLength; positivity
  have proj := plain_projection S (tourTest c root hd p) (edgeLabel c root p)
    pass ht hlo low high a B
  rw [tour_polynomial,words]
  refine Eq.mp (congrArg (SimpleProjection B (nisanWigderson K B k)) ?_) proj
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : (a t).val = tourArray c hd p t := hg t
  simp only [h,out]
  exact tour_labels c root hd p t (simpleWeight B) rfl

#print axioms tour_projection

end Andreev.Direct
