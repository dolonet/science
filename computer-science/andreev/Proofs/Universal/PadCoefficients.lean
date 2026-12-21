import TapeBelow
import AllValues
import ScaleRows

namespace Andreev.Bit

open DG29.TraceControls Andreev.Projection

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {z : ∀ i, Numbering (K i)} {k n : I → ℕ} {Z : ∀ i, Finset (K i)}

theorem FieldTime.padCoefficients (field : FieldTime x z)
    (zeros : TestTime x z (fun i a => a ∈ Z i)) (cap : WordTime x (fun i => marks (k i)))
    (ns : WordTime x (fun i => marks (n i))) (hp : ∀ i, 0 < n i)
    (hk : ∀ i, (Z i).card + n i = k i + 1) (small : ∀ i, k i < Fintype.card (K i))
    (U : ∀ i, Poly (K i) (n i)) (V : ∀ i, BoundedPolynomial (K i) (k i))
    (eq : ∀ i, (V i).val = Andreev.rootProduct (Z i) * (U i).val)
    (hu : MapTime x (fun i => Numbering.fin (n i)) z (fun i j => (U i).val.coeff j.val)) :
    WordTime x (fun i => bitTape (z i).elem (V i)) := by
  let d (i : I) := n i - 1
  have count (i : I) : n i = d i + 1 := (Nat.sub_add_cancel (hp i)).symm
  have bound (i : I) : d i < Fintype.card (K i) := by
    have := small i
    have := hk i
    have := count i
    omega
  have tape := (tapeBelow (x := x) (f := z) count U).mpr hu
  have values := (field.values_iff (ns.sub (WordTime.fixed x (marks 1))) bound).mpr tape
  exact (field.values_iff cap small).mp (field.scaledValues zeros values eq)

#print axioms FieldTime.padCoefficients

end Andreev.Bit
