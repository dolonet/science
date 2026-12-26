import Grid.ComplexityRowRule

/-! # Section 7.3. Finite-grid dictionary budgets on a row -/
namespace Grid.Complexity.Row
open Finset
variable {n : ℕ} {mode : Mode}

def Cover (n : ℕ) (mode : Mode) (f : Finset (Finset Point)) (k : ℕ) :=
  ∃ D ⊆ Recognition.family (length n) mode, D.card ≤ k ∧ D.biUnion id = f

theorem cover_equiv (f : FunctionOn n) (mode : Mode) (k : ℕ) :
    Dictionary mode f k ↔ Cover n mode (rowTable f) k := by
  classical
  constructor
  · rintro ⟨r,hr,p,hp⟩
    refine ⟨univ.image (fun i => rowTable (p i).accepts),?_,?_,?_⟩
    · intro g hg
      obtain ⟨i,_,rfl⟩ := mem_image.mp hg
      exact rule_family _
    · apply card_image_le.trans
      simpa using hr
    · ext E
      rw [mem_biUnion,mem_rowTable]
      constructor
      · rintro ⟨g,hg,he⟩
        obtain ⟨i,_,rfl⟩ := mem_image.mp hg
        obtain ⟨x,hx,rfl⟩ := mem_rowTable.mp he
        exact ⟨x,(hp _).mpr ⟨i,hx⟩,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨i,hi⟩ := (hp x).mp hx
        exact ⟨_,mem_image_of_mem _ (mem_univ i),(table_support _ _).mpr hi⟩
  · rintro ⟨D,hd,hk,he⟩
    let eqv := Fintype.equivFin (↥D)
    have h (g : ↥D) := family_rule (hd g.property)
    refine ⟨Fintype.card (↥D),by simpa using hk,fun i => (h (eqv.symm i)).choose,?_⟩
    intro x
    rw [← table_support f,← he,mem_biUnion]
    constructor
    · rintro ⟨g,hg,hx⟩
      refine ⟨eqv ⟨g,hg⟩,?_⟩
      dsimp only
      rw [eqv.symm_apply_apply,← table_support (h ⟨g,hg⟩).choose.accepts,(h ⟨g,hg⟩).choose_spec]
      exact hx
    · rintro ⟨i,hi⟩
      refine ⟨_,(eqv.symm i).property,?_⟩
      rw [← table_support (h (eqv.symm i)).choose.accepts,(h (eqv.symm i)).choose_spec] at hi
      exact hi

theorem cover_certificate (g : Finset (Finset Point)) (full : Bool) (k : ℕ) :
    Cover n (if full then .S else .R) g k ↔ Certificate.Dictionary (cells n) full g k := by
  have he : Recognition.family (length n) (if full then .S else .R) =
      (if full then fullSearches (cells n) else searches (cells n)) := by
    cases full <;> rfl
  rw [Cover,he,Certificate.Dictionary]
  constructor
  · rintro ⟨D,hd,hk,h⟩
    exact ⟨D,hk,fun _ hg => Certificate.allowed_iff.mpr (hd hg),h⟩
  · rintro ⟨D,hk,hd,h⟩
    exact ⟨D,fun _ hg => Certificate.allowed_iff.mp (hd _ hg),hk,h⟩

theorem rowTable_card (f : FunctionOn n) : (rowTable f).card = ones f := by
  classical
  unfold rowTable ones
  rw [card_image_of_injective _ support_inj,Fintype.card_subtype]

/-- Min-DNF reduces to each of the two finite-screen certificate problems. -/
theorem finite_minDNF (f : FunctionOn n) (k : ℕ) (full : Bool) :
    Certificate.Dictionary (cells (n+2)) full (rowTable (guarded f)) k ↔ DNF f k := by
  rw [← cover_certificate,← cover_equiv]
  exact proposition17_reduction f k (by cases full <;> decide)

/-- Every patch in a cover is forced to be a full-screen patch. -/
theorem finite_patches (f : FunctionOn n) (k : ℕ) :
    Cover (n+2) .I (rowTable (guarded f)) k ↔ (rowTable f).card ≤ k := by
  rw [← cover_equiv,proposition17_patch,rowTable_card]

theorem fourfold_grid (n : ℕ) :
    (cells (n+2)).powerset.card = 4 * (cells n).powerset.card := by
  rw [card_powerset,card_powerset,cells_card,cells_card,pow_add]
  ring

end Grid.Complexity.Row

