import GridRows
import Mathlib.FieldTheory.Finite.Basic

namespace Andreev.Lines

open DG285.Plane Polynomial

/-- The fixed points of the cardinal power are exactly the embedded base field. -/
theorem tower_fixed {F K : Type} [Field F] [Fintype F] [Field K]
    (t : Tower F K) (x : K) : t.σ x = x ↔ ∃ a : F, x = t.emb a := by
  classical
  let p : K[X] := X ^ Fintype.card F - X
  have hp : p ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have hroot (y : K) : y ∈ p.roots ↔ t.σ y = y := by
    rw [mem_roots hp, IsRoot.def, t.pow]
    simp [p, sub_eq_zero]
  let e : F ↪ K := ⟨t.emb, t.emb.injective⟩
  let S := (Finset.univ : Finset F).map e
  have hsubset : S ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hy
    exact Multiset.mem_toFinset.mpr ((hroot _).mpr (t.fix a))
  have hcard : p.roots.toFinset.card ≤ S.card := by
    calc
      p.roots.toFinset.card ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := card_roots' p
      _ = S.card := by
        change (X ^ Fintype.card F - X : K[X]).natDegree = S.card
        rw [FiniteField.X_pow_card_sub_X_natDegree_eq K
          (p := Fintype.card F) Fintype.one_lt_card]
        simp [S]
  have hS : S = p.roots.toFinset := Finset.eq_of_subset_of_card_le hsubset hcard
  constructor
  · intro hx
    have hxS : x ∈ S := hS ▸ Multiset.mem_toFinset.mpr ((hroot x).mpr hx)
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hxS
    exact ⟨a, ha.symm⟩
  · rintro ⟨a, rfl⟩
    exact t.fix a

#print axioms Andreev.Lines.tower_fixed

end Andreev.Lines
