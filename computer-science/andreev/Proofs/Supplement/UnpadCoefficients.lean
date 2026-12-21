import ScaleRows
import AllValues
import TapeBelow
import FilterTime
import WordArith

namespace Andreev.Bit

open DG29.TraceControls Andreev.Projection

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {z : ∀ i, Numbering (K i)} {Z : ∀ i, Finset (K i)} {n k : I → ℕ}

/-- Divide the padded values at the nonvanishing rows and interpolate. -/
theorem FieldTime.unpadCoefficients (field : FieldTime x z)
    (zeros : TestTime x z (fun i a => a ∈ Z i))
    (cap : WordTime x (fun i => marks (k i))) (ns : WordTime x (fun i => marks (n i)))
    (hp : ∀ i, 0 < n i) (hk : ∀ i, (Z i).card + n i = k i + 1)
    (small : ∀ i, k i < Fintype.card (K i))
    (U : ∀ i, Poly (K i) (n i)) (V : ∀ i, BoundedPolynomial (K i) (k i))
    (eq : ∀ i, (V i).val = Andreev.rootProduct (Z i) * (U i).val)
    (hv : WordTime x (fun i => bitTape (z i).elem (V i))) :
    MapTime x (fun i => Numbering.fin (n i)) z (fun i j => (U i).val.coeff j.val) := by
  let R (i : I) := {a : K i // a ∉ Z i}
  let r (i : I) : Numbering (R i) := (z i).subtype (fun a => a ∉ Z i)
  have outs : TestTime x z (fun i a => a ∉ Z i) := by
    refine TestTime.build _ field.size ?_
    intro J B _ w s a env ha
    exact ((zeros.pull s env).apply ha).truthNot
  have rows : SizeTime x r := outs.sizeSubtype field.size
  have addr : MapTime x r z (fun i a => (a : R i).val) := by
    refine MapTime.build _ rows field.size ?_
    intro J B _ w s a env ha
    exact (outs.pull s env).subtypeVal (field.size.pull s env) ha
  have padded := (field.values_iff cap small).mpr hv
  have values : MapTime x r z (fun i a => (U i).val.eval (a : R i).val) := by
    refine MapTime.build _ rows field.size ?_
    intro J B _ w s a env ha
    have fld := field.pull s env
    have point := (addr.pull s env).apply fld.size ha
    have value := (padded.pull s env).apply fld.size point
    have factor := ((field.rootValues zeros).pull s env).apply fld.size point
    refine (fld.div value factor).congr (fun _ => rfl) ?_
    intro j
    have nz : (Andreev.rootProduct (Z (s j))).eval (a j).val ≠ 0 :=
      fun h => (a j).property ((Andreev.eval_rootProduct_eq_zero_iff _ _).mp h)
    change marks ((z (s j)).rank ((V (s j)).val.eval (a j).val /
      (Andreev.rootProduct (Z (s j))).eval (a j).val)).val =
        marks ((z (s j)).rank ((U (s j)).val.eval (a j).val)).val
    rw [eq, Polynomial.eval_mul, mul_div_cancel_left₀ _ nz]
  have size (i : I) : n i = n i - 1 + 1 := by
    have := hp i
    omega
  have enough (i : I) : n i - 1 < Fintype.card (R i) := by
    change n i - 1 < Fintype.card {a : K i // ¬ a ∈ Z i}
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have := hk i
    have := small i
    have := hp i
    omega
  have tape := field.recoverTape
    (P := fun i => belowEquiv (K i) (n i) (n i - 1) (size i) (U i))
    rows (ns.sub (WordTime.fixed x (marks 1))) addr (fun _ => Subtype.val_injective)
    enough values
  exact (tapeBelow size U).mp tape

#print axioms Andreev.Bit.FieldTime.unpadCoefficients

end Andreev.Bit
