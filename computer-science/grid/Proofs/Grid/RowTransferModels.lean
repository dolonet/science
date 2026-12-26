import Grid.RowTransferClasses

/-! Interpretation commutes with the change of row coordinates,
including before removal of repeated or contradictory terms. -/
namespace Grid.RowTransfer
open Finset Complexity.Row Complexity.Stream
open BudgetVerify (rowEmbedding)
open Succinct
open Isolation (Term)
variable {n B : ℕ}


def relabel (u : Term Point) : Term Coord :=
  ⟨rowEmbedding.push 0 u.pos,rowEmbedding.push 0 u.neg⟩

theorem relabel_holds (u : Term Point) (A : Finset Point) :
    (relabel u).holds (rowEmbedding.push 0 A) ↔ u.holds A := by
  simp only [relabel,Isolation.Term.holds,rowEmbedding.push_disjoint,rowEmbedding.push_subset]

theorem models_transfer (n : ℕ) (D : Finset (Term Point)) :
    models (screen (side n)) (D.image relabel) = rowEmbedding.tables 0 (models (cells n) D) := by
  rw [← screen_eq]
  ext X
  rw [mem_models,rowEmbedding.mem_tables]
  constructor
  · rintro ⟨hs,v,hv,hx⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨A,hA,rfl⟩ := rowEmbedding.of_subset hs
    exact ⟨A,mem_models.mpr ⟨hA,u,hu,(relabel_holds u A).mp hx⟩,rfl⟩
  · rintro ⟨A,hA,rfl⟩
    obtain ⟨hs,u,hu,hx⟩ := mem_models.mp hA
    exact ⟨rowEmbedding.push_subset.mpr hs,relabel u,mem_image_of_mem _ hu,
      (relabel_holds u A).mpr hx⟩

theorem dictionary_transfer (n : ℕ) (D : Finset (Term Point)) :
    Grid.Dictionary (screen (side n)) (rowEmbedding.tables 0 (models (cells n) D)) ↔
      Grid.Dictionary (cells n) (models (cells n) D) := by
  have hh (U) (h : U ∈ models (cells n) D) := (mem_models.mp h).1
  have ha (V) (h : V ∈ rowEmbedding.tables 0 (models (cells n) D)) :
      V ⊆ rowEmbedding.push 0 (cells n) := by
    obtain ⟨U,hu,rfl⟩ := rowEmbedding.mem_tables.mp h
    exact rowEmbedding.push_subset.mpr (hh U hu)
  have he : ∅ ∈ rowEmbedding.tables 0 (models (cells n) D) ↔ ∅ ∈ models (cells n) D :=
    rowEmbedding.push_mem_tables (U:=∅)
  rw [← screen_eq,dictionary_invariant ha,dictionary_invariant hh]
  exact and_congr (not_congr he) (rowEmbedding.push_closed ..)

theorem clean_transfer (D : Finset (Term Point)) :
    prune (D.image relabel) = (prune D).image relabel := by
  ext u
  rw [prune,mem_filter,mem_image,mem_image]
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,h⟩
    exact ⟨t,mem_filter.mpr ⟨ht,rowEmbedding.push_disjoint.mp h⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨hm,h⟩ := mem_filter.mp ht
    exact ⟨⟨t,hm,rfl⟩,rowEmbedding.push_disjoint.mpr h⟩

def Match (n p q w : ℕ) (D : Finset (Term Coord)) (P : Prop) :=
  let X := screen (side n)
  let Y := models X D
  (∀ t ∈ prune D, t.pos.card ≤ p ∧ t.neg.card ≤ q ∧ t.width ≤ w) ∧
  (∀ a, Y ∈ Recognition.family (side n) a ↔ P) ∧
    (Grid.Dictionary X Y ↔ P) ∧ (White.Closed X Y ↔ P)

theorem transfer {p q w N : ℕ} {xs : List Record} {P : Prop}
    (h : realizes n p q w N xs P) :
    Match n p q w ((tape xs).toFinset.image relabel) P := by
  obtain ⟨_,_,hb,hc,hd,he⟩ := h
  unfold Match
  dsimp only
  rw [models_transfer,clean_transfer,dictionary_transfer]
  refine ⟨?_,family_transfer hc,hd,?_⟩
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    simpa only [relabel,Isolation.Term.width,rowEmbedding.push_card] using hb u hu
  · rw [← screen_eq,rowEmbedding.push_closed]
    exact he

end Grid.RowTransfer
