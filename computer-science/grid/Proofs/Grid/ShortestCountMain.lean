import Grid.ShortestCountOrientations
import Grid.IsolationVectors

namespace Grid.Isolation.Shortest
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]
variable {X A B D T : Finset G} {F : Finset (Term G)}

def dualFormula (F : Finset (Term G)) : Finset (Term G) := F.image Term.dual

@[simp] theorem dualFormula_dual (F : Finset (Term G)) : dualFormula (dualFormula F) = F := by
  unfold dualFormula
  rw [image_image]
  conv_rhs => rw [← image_id (s := F)]
  exact image_congr (fun t _ => by cases t; rfl)

private theorem dualTerm_injective : Function.Injective (Term.dual : Term G → Term G) := by
  intro u v e
  have he := congrArg Term.dual e
  cases u
  cases v
  exact he

theorem dualFormula_injective : Function.Injective (dualFormula : Finset (Term G) → _) :=
  image_injective dualTerm_injective

theorem dualFormula_card (F : Finset (Term G)) : (dualFormula F).card = F.card :=
  card_image_of_injective _ dualTerm_injective

theorem dualFormula_width (F : Finset (Term G)) : formulaWidth (dualFormula F) = formulaWidth F := by
  rw [formulaWidth, dualFormula, sum_image (fun _ _ _ _ e => dualTerm_injective e)]
  exact sum_congr rfl fun t _ => Nat.add_comm t.neg.card t.pos.card

theorem dualFormula_shortest (h : Valid X A B T) (hF : F ∈ shortestDNFs X A B T) :
    dualFormula F ∈ shortestDNFs X B A T := by
  obtain ⟨hc, hr⟩ := mem_shortestDNFs.mp hF
  exact mem_shortestDNFs.mpr
    ⟨(dualFormula_card F).trans hc, represents_image (hr.dual h)⟩

theorem dual_shortest_image (h : Valid X A B T) :
    shortestDNFs X B A T = (shortestDNFs X A B T).image dualFormula := by
  ext F
  rw [mem_image]
  constructor
  · intro hm
    exact ⟨dualFormula F, dualFormula_shortest h.swap hm, dualFormula_dual F⟩
  · rintro ⟨C, hC, rfl⟩
    exact dualFormula_shortest h hC

theorem dual_shortest_image_at (h : Valid X A B T) (k : ℕ) :
    shortestDNFsAt X B A T k = (shortestDNFsAt X A B T k).image dualFormula := by
  unfold shortestDNFsAt
  rw [dual_shortest_image h, filter_image]
  congr 1
  apply filter_congr
  intro F _
  rw [dualFormula_width]

theorem dual_shortest_card (h : Valid X A B T) :
    (shortestDNFs X B A T).card = (shortestDNFs X A B T).card := by
  rw [dual_shortest_image h, card_image_of_injective _ dualFormula_injective]

theorem dual_shortest_card_at (h : Valid X A B T) (k : ℕ) :
    (shortestDNFsAt X B A T k).card = (shortestDNFsAt X A B T k).card := by
  rw [dual_shortest_image_at h k, card_image_of_injective _ dualFormula_injective]

theorem theorem18_black_total (h : Valid X D ∅ T) (hD : 1 < D.card) :
    (shortestDNFs X D ∅ T).card = 3 ^ (edges D T).card :=
  (shortest_black_card h).trans (admissible_count hD)

theorem theorem18_black_at (h : Valid X D ∅ T) (hD : 1 < D.card) (j : ℕ) :
    (shortestDNFsAt X D ∅ T (T.card * D.card + j)).card =
      2 ^ j * (edges D T).card.choose j :=
  (shortest_black_card_at h j).trans (admissible_count_at hD j)

theorem singleton_white_DNF_image (h : Valid X ∅ D T) (hD : D.card = 1) (j : ℕ) :
    shortestDNFsAt X ∅ D T (T.card * D.card + j) =
      (acyclicDigraphs T j).image (dualFormula ∘ arcFormula D T) := by
  rw [dual_shortest_image_at h.swap, singleton_DNF_image h.swap hD, image_image]

theorem theorem18_white_singleton (h : Valid X ∅ D T) (hD : D.card = 1) (j : ℕ) :
    (shortestDNFsAt X ∅ D T (T.card * D.card + j)).card = (acyclicDigraphs T j).card :=
  (dual_shortest_card_at h.swap _).trans (theorem18_black_singleton h.swap hD j)

theorem theorem18_white_total (h : Valid X ∅ D T) (hD : 1 < D.card) :
    (shortestDNFs X ∅ D T).card = 3 ^ (edges D T).card :=
  (dual_shortest_card h.swap).trans (theorem18_black_total h.swap hD)

theorem theorem18_white_at (h : Valid X ∅ D T) (hD : 1 < D.card) (j : ℕ) :
    (shortestDNFsAt X ∅ D T (T.card * D.card + j)).card =
      2 ^ j * (edges D T).card.choose j :=
  (dual_shortest_card_at h.swap _).trans (theorem18_black_at h.swap hD j)

/-- The three cases of Theorem 18 for unordered DNFs, with size refined by literal count. -/
theorem theorem18 (h : Valid X A B T) :
    (A.Nonempty → B.Nonempty → shortestDNFs X A B T = {T.image (placed A B)}) ∧
    ((A = ∅ ∨ B = ∅) →
      let D := A ∪ B
      (1 < D.card →
        (shortestDNFs X A B T).card = 3 ^ (edges D T).card ∧
        ∀ j, (shortestDNFsAt X A B T (T.card * D.card + j)).card =
          2 ^ j * (edges D T).card.choose j) ∧
      (D.card = 1 → ∀ j, (shortestDNFsAt X A B T (T.card * D.card + j)).card =
        (acyclicDigraphs T j).card)) := by
  refine ⟨theorem18_both_colours h, ?_⟩
  rintro (rfl | rfl)
  · simp only [empty_union]
    exact ⟨fun hD => ⟨theorem18_white_total h hD, theorem18_white_at h hD⟩,
      theorem18_white_singleton h⟩
  · simp only [union_empty]
    exact ⟨fun hD => ⟨theorem18_black_total h hD, theorem18_black_at h hD⟩,
      theorem18_black_singleton h⟩

end Grid.Isolation.Shortest
