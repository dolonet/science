import GridRows

namespace Andreev.Lines

open DG285.Plane
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [Field K] {s : ℕ}

noncomputable def selectedLines (t : Tower F K) (z : Scheme F s) : Finset K :=
  (((Finset.univ.map z.A) ×ˢ Finset.univ) ∪
    (Finset.univ ×ˢ (Finset.univ.map z.B))).map (addr t)

theorem mem_selectedLines (t : Tower F K) (z : Scheme F s) (x : K) :
    x ∈ selectedLines t z ↔ ∃ a b : F, x = t.pt a b ∧
      ((∃ i, a = z.A i) ∨ ∃ j, b = z.B j) := by
  constructor
  · intro hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_map.mp hx
    refine ⟨a, b, rfl, ?_⟩
    simpa [eq_comm] using hab
  · rintro ⟨a, b, rfl, hab⟩
    apply Finset.mem_map.mpr
    refine ⟨(a, b), ?_, rfl⟩
    simpa [eq_comm] using hab

theorem card_selectedLines (t : Tower F K) (z : Scheme F s) :
    (selectedLines t z).card + s*s = 2*s*Fintype.card F := by
  let A := Finset.univ.map z.A
  let B := Finset.univ.map z.B
  have hInter : ((A ×ˢ (Finset.univ : Finset F)) ∩ (Finset.univ ×ˢ B)) =
      A ×ˢ B := by
    ext x
    simp
  have h := Finset.card_union_add_card_inter (A ×ˢ (Finset.univ : Finset F))
    (Finset.univ ×ˢ B)
  rw [hInter] at h
  simp [A, B] at h
  rw [selectedLines, Finset.card_map, h]
  ring

#print axioms Andreev.Lines.mem_selectedLines
#print axioms Andreev.Lines.card_selectedLines

end Andreev.Lines
