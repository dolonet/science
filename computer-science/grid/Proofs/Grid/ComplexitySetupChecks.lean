import Grid.ComplexityAxes

/-! # Appendix A. Bounded scans for the candidate tests

The mask of a rejected candidate can have a large bounding box. The checks
compare cardinalities and do not enumerate that box. Counts are needed
only after a candidate with a nonempty fitting list passes validation.
-/
namespace Grid.Recognition.Setup
open Finset
open Complexity (Mode)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
variable {X A B T : Finset (ι → ℤ)} {L H : Finset (Finset (ι → ℤ))}

def paired (A T : Finset (ι → ℤ)) (L : Finset (Finset (ι → ℤ))) :=
  (∀ E ∈ L, ∃ t ∈ T, shift A t = E) ∧ (∀ t ∈ T, ∃ E ∈ L, shift A t = E)

theorem paired_eq : paired A T L ↔ L = T.image (shift A) := by
  constructor
  · rintro ⟨hl,ht⟩
    refine Subset.antisymm (fun E h => mem_image.mpr (hl E h)) ?_
    intro E h
    obtain ⟨t,ht',rfl⟩ := mem_image.mp h
    obtain ⟨F,hF,e⟩ := ht t ht'
    exact e.symm ▸ hF
  · rintro rfl
    exact ⟨fun _ h => mem_image.mp h, fun t ht => ⟨_,mem_image_of_mem _ ht,rfl⟩⟩

def feasible (X A B T : Finset (ι → ℤ)) :=
  (∀ a ∈ A, ∀ b ∈ B, a ≠ b) ∧ (A ∪ B).Nonempty ∧ T.Nonempty ∧
  ∀ t ∈ T, ∀ a ∈ A ∪ B, ∃ x ∈ X, a+t = x

theorem feasible_eq : feasible X A B T ↔ Valid X A B T := by
  constructor
  · rintro ⟨hd,hm,ht,hf⟩
    refine ⟨disjoint_left.mpr (fun x ha hb => hd x ha x hb rfl),hm,ht,?_⟩
    intro v hv x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,e⟩ := hf _ hv _ ha
    exact e.symm ▸ hy
  · intro h
    refine ⟨fun a ha b hb he => disjoint_left.mp h.sep ha (he.symm ▸ hb),h.mask,h.active,?_⟩
    exact fun t ht a ha => ⟨_,h.fits _ ht (shifted ha t),rfl⟩

def sizes (n : ι → ℤ) (m : Mode) (D T : Finset (ι → ℤ)) :=
  (m ≠ .R → T.card = volume (n - sides D + 1)) ∧
  (m = .I → D.card = volume (sides D))

theorem sizes_eq (m : Mode) (hv : Valid (screen n) A B T) (hn : low (A ∪ B) = 0) :
    sizes n m (A ∪ B) T ↔ require n m A B T := by
  have hd : A ∪ B ∈ shapes (axes ι) (screen n) :=
    mem_shapes.mpr ⟨hv.mask,hn,hv.active.mono hv.allowed⟩
  have hs : A ∪ B ⊆ box (sides (A ∪ B)) := by
    rw [← shape_hull hd]
    exact subset_hull hv.mask
  have eq (U V : Finset (ι → ℤ)) (h : U ⊆ V) : U.card = V.card ↔ U = V :=
    ⟨fun e => eq_of_subset_of_card_le h e.ge,congrArg card⟩
  rw [sizes,← screen_card,← shape_fits hd,← box_card,eq _ _ hv.allowed,eq _ _ hs]
  cases m <;> simp [require]

def check (n : ι → ℤ) (m : Mode) (L H : Finset (Finset (ι → ℤ)))
    (A B T : Finset (ι → ℤ)) :=
  feasible (screen n) A B T ∧ low (A ∪ B) = 0 ∧ sizes n m (A ∪ B) T ∧
  paired A T L ∧ paired B T H

theorem check_eq (m : Mode) :
    check n m L H A B T ↔ DFS.good (axes ι) (screen n) (require n m) L H (A,B,T) := by
  rw [check,feasible_eq,paired_eq,paired_eq]
  apply and_congr_right
  intro hv
  apply and_congr_right
  intro hn
  rw [sizes_eq m hv hn]

theorem recover_size (L H : Finset (Finset (ι → ℤ))) (X : Finset (ι → ℤ))
    (hl : L.card ≤ X.card) (hh : H.card ≤ X.card)
    (hL : ∀ F ∈ L, F ⊆ X) (hH : ∀ F ∈ H, F ⊆ X) :
    let (A,B,T) := recover (axes ι) L H
    A.card ≤ X.card ∧ B.card ≤ X.card ∧ T.card ≤ X.card := by
  have bound (U : Finset (Finset (ι → ℤ))) (h : ∀ F ∈ U, F ⊆ X) :
      (sample U).card ≤ X.card := by
    by_cases hn : U.Nonempty
    · exact card_le_card (h _ (sample_mem hn))
    · simp [sample,hn]
  have hw : (if colour (axes ι) L = ∅ then H else L).card ≤ X.card := by split <;> assumption
  dsimp only [recover]
  constructor
  · simpa [colour] using bound L hL
  constructor
  · simpa [colour] using bound H hH
  · rw [shift_card,Anchor.norm,shift_card]
    exact card_image_le.trans hw

theorem compile_cell {i v : ι → ℤ} {b : Bool} (T A B : Finset (ι → ℤ)) :
    v ∈ DFS.allow A B T i b ↔
      v ∈ T ∧ ∀ x ∈ (if b then B else A), x+v ≠ i := by
  have h (U : Finset (ι → ℤ)) : i ∉ shift U v ↔ ∀ x ∈ U, x+v ≠ i := by
    simp [shift]
  cases b <;> simp only [DFS.allow,Bool.false_eq_true,if_false,if_true,mem_filter,h]

end Grid.Recognition.Setup

