import Grid.ImplicationGraph

/-! No set of visited vertices is needed on the guessing tape. The
sets in this proof only establish the stopping time for single paths. -/
namespace Grid.Implication
open Finset Succinct
open Isolation (Term)

inductive Walk {α : Type} (R : α → α → Prop) (s : α) : ℕ → α → Prop
  | start : Walk R s 0 s
  | stay {n t} : Walk R s n t → Walk R s (n+1) t
  | step {n t u} : Walk R s n t → R t u → Walk R s (n+1) u

variable {α : Type} {R : α → α → Prop} {s t : α}

theorem walk_reach {n : ℕ} (h : Walk R s n t) : Relation.ReflTransGen R s t := by
  induction h with
  | start => exact .refl
  | stay _ ih => exact ih
  | step _ h ih => exact .tail ih h

theorem reach_walk (V : Finset α) (hs : s ∈ V) (hr : ∀ a b, R a b → b ∈ V)
    (h : Relation.ReflTransGen R s t) : Walk R s V.card t := by
  classical
  let W (k : ℕ) := V.filter (Walk R s k)
  have st (k : ℕ) : Walk R s k s := by
    induction k with
    | zero => exact .start
    | succ k ih => exact .stay ih
  have large (k : ℕ) (hn : ¬Walk R s k t) : k < (W k).card := by
    induction k with
    | zero => exact card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,.start⟩⟩
    | succ k ih =>
      have sub : W k ⊆ W (k+1) := by
        intro a ha
        obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨h₁,.stay h₂⟩
      have neq : ¬ W (k+1) ⊆ W k := by
        intro rev
        apply hn
        apply Walk.stay
        clear hn ih
        induction h with
        | refl => exact st _
        | @tail a b _ hab hi =>
          exact (mem_filter.mp (rev (mem_filter.mpr ⟨hr _ _ hab,.step hi hab⟩))).2
      exact lt_of_le_of_lt (ih fun h' => hn (.stay h')) (card_lt_card ⟨sub,neq⟩)
  by_contra hn
  exact (not_lt.mpr (card_le_card (filter_subset ..))) (large V.card hn)

variable {G : Type} [DecidableEq G] {X : Finset G} {D : Finset (Term G)}

theorem small_path {u v : Lit G} (hu : u.1 ∈ X) :
    Reach X D u v ↔ Walk (edge X D) u (2 * X.card) v := by
  refine ⟨fun h => ?_, walk_reach⟩
  have hw := reach_walk (X ×ˢ (univ : Finset Bool)) (mem_product.mpr ⟨hu,mem_univ _⟩)
    (R := edge X D) (fun _ _ h' => mem_product.mpr ⟨h'.2.1,mem_univ _⟩) h
  simpa [mul_comm] using hw

theorem unsat_walks (hw : AtMost D 2) :
    ¬ SatCNF X D ↔ emptyClause X D ∨ ∃ u : Lit G, u.1 ∈ X ∧
      Walk (edge X D) u (2*X.card) (flip u) ∧ Walk (edge X D) (flip u) (2*X.card) u := by
  rw [unsat_iff hw]
  apply or_congr_right
  unfold conflict
  exact exists_congr fun u => and_congr_right fun h =>
    and_congr (small_path h) (small_path (u := flip u) h)

end Grid.Implication
