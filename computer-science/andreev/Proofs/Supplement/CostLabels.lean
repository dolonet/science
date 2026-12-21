import PositiveTable

namespace Andreev.Cuts

open Andreev.Network Andreev.Projection

/-- The nonnegative verifier projection labels every cell by its table entry and readout. -/
theorem cost_labels {K : Type} [Field K] [Fintype K] {n m k : ℕ}
    (c : RawCircuit n m) (t : ReadableTable K k c.accepted) :
    ∃ u : K × K → Factor ℝ (Fin n × Bool),
      (∀ i, scalar (u i) = 0 ∨ scalar (u i) = 1) ∧ imageNW k u = verifierSum c ∧
      (∀ x y, u (x,y) = Sum.inl 0 ↔ t.matrix x y = false) ∧
      (∀ x y, u (x,y) = Sum.inl 1 ↔ t.matrix x y = true ∧ ∀ j, t.address j ≠ x) ∧
      (∀ x y j b, u (x,y) = Sum.inr (j,b) ↔ t.address j = x ∧ y ∈ t.symbols j b) := by
  classical
  let table : Table K K (BoundedPolynomial K k) :=
    ⟨fun p x => p.val.eval x, fun x y => t.matrix x y = true⟩
  let lists : DG29.NW.LabeledLists t.address table.marked :=
    ⟨t.symbols, t.partition, t.disjoint⟩
  let rep := lists.toRepresentation c.accepted t.equiv t.reads
  let u : K × K → Factor ℝ (Fin n × Bool) := fun cell =>
    if t.matrix cell.1 cell.2 = true then
      if h : ∃ j, t.address j = cell.1 then
        Sum.inr (Classical.choose h, rep.read (Classical.choose h) cell.2)
      else Sum.inl 1
    else Sum.inl 0
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro cell
    dsimp only [u]
    split
    · split <;> exact Or.inr rfl
    · exact Or.inl rfl
  · have hcell : (fun cell => asPoly (u cell)) =
        fun cell => rep.cellWeight (fun i b => MvPolynomial.X (i, b)) cell.1 cell.2 := by
      funext cell
      dsimp only [u, Representation.cellWeight]
      change asPoly (u cell) = _
      by_cases hm : t.matrix cell.1 cell.2 = true
      · have hm' : rep.marked cell.1 cell.2 := hm
        rw [if_pos hm']
        by_cases ha : ∃ j, t.address j = cell.1
        · have ha' : ∃ j, rep.address j = cell.1 := ha
          rw [dif_pos ha']
          simp [u, hm, ha, asPoly]
        · have ha' : ¬ ∃ j, rep.address j = cell.1 := ha
          rw [dif_neg ha']
          simp [u, hm, ha, asPoly]
      · have hm' : ¬ rep.marked cell.1 cell.2 := hm
        rw [if_neg hm']
        simp [u, hm, asPoly]
    rw [imageNW, hcell]
    simpa only [RingHom.comp_id, verifierSum, words] using
      nisanWigderson_projection rep (fun _ _ => rfl) (RingHom.id ℝ)
  · intro x y
    cases hm : t.matrix x y
    · simp [u, hm]
    · by_cases ha : ∃ j, t.address j = x <;> simp [u, hm, ha]
  · intro x y
    cases hm : t.matrix x y
    · simp [u, hm]
    · by_cases ha : ∃ j, t.address j = x <;> simp [u, hm, ha, ← not_exists]
  · intro x y j b
    have read_mem {i : Fin n} {a : Bool} (h : y ∈ t.symbols i a) :
        rep.read i y = a :=
      lists.read_of_mem h
    constructor
    · intro hu
      by_cases hm : t.matrix x y = true
      · by_cases ha : ∃ i, t.address i = x
        · have hpair : Classical.choose ha = j ∧ rep.read (Classical.choose ha) y = b := by
            simpa [u, hm, ha] using hu
          have hx : t.address j = x := hpair.1 ▸ Classical.choose_spec ha
          have hr : rep.read j y = b := hpair.1 ▸ hpair.2
          refine ⟨hx, ?_⟩
          rcases (t.partition j y).mp (hx.symm ▸ hm) with hfalse | htrue
          · have hb : false = b := (read_mem hfalse).symm.trans hr
            exact hb ▸ hfalse
          · have hb : true = b := (read_mem htrue).symm.trans hr
            exact hb ▸ htrue
        · simp [u, hm, ha] at hu
      · simp [u, hm] at hu
    · rintro ⟨hx, hy⟩
      have ha : ∃ i, t.address i = x := ⟨j, hx⟩
      have hm : t.matrix x y = true := by
        rw [← hx, t.partition]
        cases b
        · exact Or.inl hy
        · exact Or.inr hy
      have hi : Classical.choose ha = j :=
        t.address.injective ((Classical.choose_spec ha).trans hx.symm)
      simp [u, hm, ha, hi, read_mem hy]

#print axioms Andreev.Cuts.cost_labels

end Andreev.Cuts
