import BuildSquare

namespace Andreev.Bit

open Polynomial DG285.Membership.FieldInput

/-- Tabulate a field of square order and its inclusion map from an arbitrary
timed finite-field presentation. -/
theorem colorSquare {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {p : I → ℕ} [∀ i, Fact (p i).Prime] {f : ∀ i, Polynomial (ZMod (p i))}
    [∀ i, Fact (Irreducible (f i))] (monic : ∀ i, (f i).Monic)
    (modulus : PolyCost x f) (base : WordTime x (fun i => marks (p i)))
    (degree : WordTime x (fun i => marks (f i).natDegree))
    (order : WordTime x (fun i => marks (Q (f i)))) :
    ∃ (Y : I → Type) (_ : ∀ i, Field (Y i)) (_ : ∀ i, Fintype (Y i))
      (y : ∀ i, Numbering (Y i)) (ι : ∀ i, AdjoinRoot (f i) →+* Y i),
      FieldTime x y ∧
        MapTime x (fun i => Numbering.ofEquiv (index (f i) (monic i))) y (fun i a => ι i a) ∧
        ∀ i, Fintype.card (Y i) = (Q (f i))^2 := by
  let d (i : I) := (f i).natDegree * 2
  have hd (i : I) : d i ≠ 0 :=
    (Nat.mul_pos (Fact.out : Irreducible (f i)).natDegree_pos (by decide)).ne'
  let g (i : I) := DG29.Presentation.modulus (p i) (d i)
  have gMonic (i : I) : (g i).Monic := DG29.Presentation.monic _ _
  have gDegree (i : I) : (g i).natDegree = d i := DG29.Presentation.degree _ _
  letI (i : I) : Fact (Irreducible (g i)) :=
    ⟨DG29.Presentation.irreducible _ _ (hd i)⟩
  letI (i : I) : Fintype (AdjoinRoot (g i)) := residueFintype (g i) (gMonic i)
  letI (i : I) : CharP (AdjoinRoot (g i)) (p i) :=
    charP_of_injective_algebraMap' (ZMod (p i)) (AdjoinRoot (g i)) (p i)
  have square (i : I) : Fintype.card (AdjoinRoot (g i)) = (Q (f i))^2 := by
    rw [card_residue (g i) (gMonic i), gDegree]
    exact pow_mul _ _ _
  have dTime : WordTime x (fun i => marks (d i)) :=
    degree.mul (WordTime.fixed x (marks 2))
  have qTime : WordTime x (fun i => marks (p i ^ d i)) :=
    (order.mul order).congr (fun _ => rfl) (fun i => by
      change marks ((p i ^ (f i).natDegree) * (p i ^ (f i).natDegree)) = marks (p i ^ d i)
      rw [show d i = (f i).natDegree * 2 from rfl, pow_mul, pow_two])
  have lower := WordTime.modulusArray (p := p) (d := d) base dTime qTime hd
  have time := extension_field_time (p := p) (f := g) gMonic base
    (dTime.congr (fun _ => rfl) (fun i => congrArg marks (gDegree i).symm)) lower
    (qTime.congr (fun _ => rfl) (fun i => congrArg (fun n => marks (p i ^ n)) (gDegree i).symm))
  obtain ⟨ι, map⟩ := time.embedSquare monic modulus base degree order square
  exact ⟨fun i => AdjoinRoot (g i), fun _ => inferInstance, fun _ => inferInstance,
    _, ι, time, map, square⟩

#print axioms Andreev.Bit.colorSquare

end Andreev.Bit
