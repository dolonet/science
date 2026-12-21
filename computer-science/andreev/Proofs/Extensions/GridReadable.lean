import ReadableTable
import Reduction

namespace Andreev.Lines

open Andreev.Network Andreev.Projection DG285.Plane

/-- View the grid representation as a readable table with one symbol per bit. -/
theorem grid_readable {n s k : ℕ} {K : Type} [Field K]
    (c : DG285.Grid.Circuit n s) (r : Result K c k)
    (acc : (Fin n → Bool) → Prop) (eq : ∀ b, DG285.Grid.accepted c b ↔ acc b) :
    ∃ a : ReadableTable K k acc,
      (∀ i b, (a.symbols i b).card = 1) ∧ (∀ x y, a.matrix x y = true ↔ r.rep.marked x y) ∧
      a.address = r.rep.address ∧
      ∀ i b y, y ∈ a.symbols i b ↔ r.rep.marked (r.rep.address i) y ∧ r.rep.read i y = b := by
  classical
  let matrix := fun x y => decide (r.rep.marked x y)
  have matrix_iff (x y : K) : matrix x y = true ↔ r.rep.marked x y := by
    simp [matrix]
  let symbol := fun i => Classical.choose (r.singleton i)
  let symbols : Fin n → Bool → Finset K := fun i b => {symbol i b}
  have marked_iff (i : Fin n) (y : K) :
      r.rep.marked (r.rep.address i) y ↔ ∃ b, y = symbol i b :=
    (Classical.choose_spec (r.singleton i)).1 y
  have read_symbol (i : Fin n) (b : Bool) : r.rep.read i (symbol i b) = b :=
    (Classical.choose_spec (r.singleton i)).2 b
  have mem_symbols (i : Fin n) (b : Bool) (y : K) :
      y ∈ symbols i b ↔ r.rep.marked (r.rep.address i) y ∧ r.rep.read i y = b := by
    simp only [symbols, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨(marked_iff _ _).mpr ⟨b, rfl⟩, read_symbol i b⟩
    · rintro ⟨marked, read⟩
      obtain ⟨b', rfl⟩ := (marked_iff _ _).mp marked
      rw [read_symbol] at read
      rw [read]
  let fit : {f : BoundedPolynomial K k // ∀ x, matrix x (f.val.eval x) = true} ≃
      {f // r.rep.toTable.Contains f} :=
    Equiv.subtypeEquiv (Equiv.refl _) (by
      intro f
      unfold Table.Contains
      simp only [Equiv.refl_apply, matrix_iff, r.onPoly])
  let inputs : {b // r.rep.accepts b} ≃ {b // acc b} :=
    Equiv.subtypeEquiv (Equiv.refl _) (by
      intro b
      rw [r.onBits]
      exact eq b)
  let a : ReadableTable K k acc :=
    { matrix := matrix
      address := r.rep.address
      symbols := symbols
      partition := by
        intro i y
        simp only [matrix_iff, mem_symbols]
        cases r.rep.read i y <;> simp
      disjoint := by
        intro i
        refine Finset.disjoint_left.mpr fun {y} hfalse htrue => ?_
        exact Bool.false_ne_true
          (((mem_symbols i false y).mp hfalse).2.symm.trans ((mem_symbols i true y).mp htrue).2)
      equiv := fit.trans (r.rep.equiv.trans inputs)
      reads := by
        intro f i
        apply (mem_symbols _ _ _).mpr
        refine ⟨(matrix_iff _ _).mp (f.property _), ?_⟩
        have h := r.rep.read_eq (fit f) i
        rw [r.onPoly] at h
        exact h }
  exact ⟨a, fun _ _ => Finset.card_singleton _, matrix_iff, rfl, mem_symbols⟩

#print axioms Andreev.Lines.grid_readable

end Andreev.Lines
