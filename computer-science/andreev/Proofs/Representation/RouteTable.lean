import LightDensity
import LightSet
import Balance
import MeetingLoad
import Trails
import ShortWords

namespace Andreev.Word

open Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

def Table (c : K) (S : Finset (Option K)) (r : Option K → Option K → Finset (Option K))
    (L : ℕ) : Prop :=
  Fintype.card K ≤ 8 * S.card ∧
  (∀ x ∈ S, ∀ y ∈ S, x ∈ r x y ∧ y ∈ r x y ∧ Joined c (r x y) ∧ (r x y).card ≤ 2*L) ∧
  ∀ z, ((S ×ˢ S).filter fun p => z ∈ r p.1 p.2).card ≤ Fintype.card K * (32*L)

private theorem choose_index {X A : Type} [DecidableEq X] [Fintype A] [Nonempty A]
    (S : Finset X) (m : X → X → X) (f : A → X → X)
    (h : ∀ x ∈ S, ∀ y ∈ S, m x y ∈ univ.image (fun i => f i x)) :
    ∃ idx : X → X → A, ∀ x ∈ S, ∀ y ∈ S, f (idx x y) x = m x y := by
  have pick (x y : X) : ∃ i, x ∈ S → y ∈ S → f i x = m x y := by
    by_cases test : x ∈ S ∧ y ∈ S
    · obtain ⟨i, _, he⟩ := mem_image.mp (h x test.1 y test.2)
      exact ⟨i, fun _ _ => he⟩
    · exact ⟨Classical.arbitrary A, fun hx hy => (test ⟨hx,hy⟩).elim⟩
  choose idx hidx using pick
  exact ⟨idx, fun x hx y hy => hidx x y hx hy⟩

private theorem swap_bound {X : Type} [DecidableEq X] (S : Finset X) (p : X → X → Prop)
    [∀ x y, Decidable (p x y)] :
    ((S ×ˢ S).filter fun t => p t.2 t.1).card ≤
      ((S ×ˢ S).filter fun t => p t.1 t.2).card := by
  rw [← card_image_of_injective _ Prod.swap_injective]
  apply card_le_card
  rintro _ h
  obtain ⟨⟨x,y⟩,hmem,rfl⟩ := mem_image.mp h
  obtain ⟨hxy,hp⟩ := mem_filter.mp hmem
  exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hxy).symm, hp⟩

/-- Routes along prescribed word indices form a table when their meeting points are balanced. -/
theorem table_of_indices {c : K} (hc : c ≠ 0) (w : K → List Bool) {L : ℕ}
    (hl : ∀ i, (w i).length + 1 ≤ L) (S : Finset (Option K))
    (hS : Fintype.card K ≤ 8 * S.card) (m : Option K → Option K → Option K)
    (hm : Balanced (fun x => univ.image (fun i => walk c (w i) x)) S m)
    (i j : Option K → Option K → K)
    (hi : ∀ x ∈ S, ∀ y ∈ S, walk c (w (i x y)) x = m x y)
    (hj : ∀ y ∈ S, ∀ x ∈ S, walk c (w (j y x)) y = m x y) :
    Table c S (fun x y => trail c x (w (i x y)) ∪ trail c y (w (j y x))) L := by
  let f (i : K) := walk c (w i)
  let H (i : K) (x : Option K) := trail c x (w i)
  let r (x y : Option K) := H (i x y) x ∪ H (j y x) y
  have load (a z) : (univ.filter fun x => z ∈ H a x).card ≤ L :=
    (trail_load hc z (w a)).trans (hl a)
  refine ⟨hS, ?_, ?_⟩
  · intro x hx y hy
    refine ⟨mem_union_left _ (trail_start _ _ _), mem_union_right _ (trail_start _ _ _), ?_, ?_⟩
    · apply Joined.union (trail_joined _ _ _) (trail_joined _ _ _) (z := m x y)
      · rw [← hi x hx y hy]; exact trail_end _ _ _
      · rw [← hj y hy x hx]; exact trail_end _ _ _
    · refine (card_union_le _ _).trans ?_
      rw [two_mul]
      exact Nat.add_le_add ((trail_card _ _ _).trans (hl _)) ((trail_card _ _ _).trans (hl _))
  · intro z
    have h₁ := half_load S m f H i L load hm.2.1 hi z
    have h₂ := (swap_bound S (fun y x => z ∈ H (j y x) y)).trans
      (half_load S (fun y x => m x y) f H j L load hm.2.2 hj z)
    simp only [r, mem_union, filter_or]
    exact (card_union_le _ _).trans ((Nat.add_le_add h₁ h₂).trans (le_of_eq (by ring)))

theorem routes_of_words {c : K} (hc : c ≠ 0) (w : K → List Bool)
    (hw : Function.Injective (fun i => walk c (w i))) {L : ℕ} (hl : ∀ i, (w i).length + 1 ≤ L) :
    ∃ S r, Table c S r L := by
  let f (i : K) := walk c (w i)
  let R (x : Option K) := univ.image (fun i => f i x)
  have hn : Fintype.card (Option K) ≤ 2 * Fintype.card K := by
    have := Fintype.card_pos (α := K)
    rw [Fintype.card_option]
    omega
  have agree (i j : K) (h : i ≠ j) :
      (univ.filter fun x => f i x = f j x).card ≤ 2 := by
    convert walk_agreement hc (hw.ne h) using 4
  obtain ⟨S, hS, hlight⟩ := light_set R (images_dense f hn agree)
  obtain ⟨m, hm⟩ := balanced_meet R S hlight
  obtain ⟨i, hi⟩ := choose_index S m f (fun x hx y hy => (mem_inter.mp (hm.1 x hx y hy)).1)
  obtain ⟨j, hj⟩ := choose_index S (fun x y => m y x) f
    (fun x hx y hy => (mem_inter.mp (hm.1 y hy x hx)).2)
  have hcard : Fintype.card K ≤ 8 * S.card :=
    (show Fintype.card K ≤ Fintype.card (Option K) by simp).trans hS
  exact ⟨S, _, table_of_indices hc w hl S hcard m hm i j hi hj⟩

theorem route_table (K : Type) [Field K] [DecidableEq K] [Fintype K] {L : ℕ} (hl : 1 ≤ L)
    (hlen : Fintype.card K ≤ 2^L) (hq : 2 + 4*(10*L)^2 ≤ Fintype.card K) :
    ∃ (c : K), ∃ S r, c ≠ 0 ∧ c^6 ≠ 1 ∧ Table c S r (34*L + 1) := by
  obtain ⟨c,hc,h6,w,hw,hi⟩ := short_words K hl hlen hq
  obtain ⟨S,r,hr⟩ := routes_of_words hc w hi (fun i => Nat.add_le_add_right (hw i) 1)
  exact ⟨c,S,r,hc,h6,hr⟩

#print axioms table_of_indices
#print axioms routes_of_words
#print axioms route_table

end
end Andreev.Word
