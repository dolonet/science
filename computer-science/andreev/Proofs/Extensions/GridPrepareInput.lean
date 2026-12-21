import GridInput

namespace Andreev.Bit

open DG285.Plane Andreev.Lines DG285.Membership.FieldInput
open scoped Classical

attribute [local instance] GridInput.fieldFin

/-- Prepare the subfield, tower and retained grid uniformly in the input word. -/
theorem GridInput.prepare :
    ∃ (F : GridInput → Type) (_ : ∀ i, Field (F i)) (_ : ∀ i, Fintype (F i))
      (f : ∀ i, Numbering (F i))
      (t : ∀ i, Tower (F i) (AdjoinRoot i.f))
      (u : ∀ i, Scheme (F i) i.s)
      (g : ∀ i, KeptGrid (t i) (u i) i.k),
      GridTime GridInput.word f GridInput.number g ∧ ∀ i, Fintype.card (F i) = i.P := by
  choose p m prime pos eq using fun i : GridInput => (isPrimePow_nat_iff i.P).mp i.power
  letI : ∀ i, Fact (p i).Prime := fun i => ⟨prime i⟩
  have hc (i : GridInput) : Fintype.card (AdjoinRoot i.f) = i.P ^ (2*i.r) :=
    (card_residue i.f i.monic).trans i.card
  have h := (WordTime.self GridInput.word).right
  obtain ⟨f, t, u, g, time⟩ := GridInput.field_time.buildGrid
    p m GridInput.r (fun i => (pos i).ne') GridInput.hr
    (fun i => by rw [eq]; exact hc i)
    (by simpa only [eq] using h.right.right.right.right)
    h.left h.right.right.right.left GridInput.hs
    (fun i => by rw [eq]; exact i.big)
    (fun i => by rw [eq]; exact i.low)
    (fun i => by rw [eq, card_residue]; exact i.gap)
  exact ⟨fun i => GaloisField (p i) (m i), inferInstance, inferInstance, f, t, u, g, time,
    fun i => (GaloisField.card (p i) (m i) (pos i).ne').trans (eq i)⟩

#print axioms GridInput.prepare

end Andreev.Bit
