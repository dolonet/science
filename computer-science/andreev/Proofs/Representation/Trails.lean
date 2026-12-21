import Turns

open Finset

namespace Andreev.Word

variable {K : Type} [Field K] [DecidableEq K]

def Joined (c : K) (S : Finset (Option K)) : Prop :=
  ∀ P : Option K → Prop,
    (∀ x ∈ S, ∀ b, step c b x ∈ S → (P x ↔ P (step c b x))) →
    ∀ x ∈ S, ∀ y ∈ S, P x ↔ P y

theorem Joined.union {c : K} {s t : Finset (Option K)} (hs : Joined c s)
    (ht : Joined c t) {z : Option K} (hz : z ∈ s) (hz' : z ∈ t) :
    Joined c (s ∪ t) := by
  intro P hP
  have link (x : Option K) (hx : x ∈ s ∪ t) : P x ↔ P z := by
    rcases mem_union.mp hx with hx | hx
    · exact hs P (fun a ha b hb => hP a (mem_union_left _ ha) b (mem_union_left _ hb))
        x hx z hz
    · exact ht P (fun a ha b hb => hP a (mem_union_right _ ha) b (mem_union_right _ hb))
        x hx z hz'
  exact fun x hx y hy => (link x hx).trans (link y hy).symm

/-- The word acts from right to left, so record the endpoint of each suffix. -/
noncomputable def trail (c : K) (x : Option K) : List Bool → Finset (Option K)
  | [] => {x}
  | b :: w => insert (step c b (walk c w x)) (trail c x w)

theorem trail_start (c : K) (x : Option K) (w : List Bool) : x ∈ trail c x w := by
  induction w with
  | nil => exact mem_singleton_self _
  | cons b w ih => exact mem_insert_of_mem ih

theorem trail_end (c : K) (x : Option K) (w : List Bool) :
    walk c w x ∈ trail c x w := by
  cases w with
  | nil => exact mem_singleton_self _
  | cons b w => exact mem_insert_self _ _

theorem trail_joined (c : K) (x : Option K) (w : List Bool) : Joined c (trail c x w) := by
  induction w with
  | nil =>
    intro P _ a ha b hb
    rw [mem_singleton.mp ha, mem_singleton.mp hb]
  | cons b w ih =>
    intro P hP
    have link (a : Option K) (ha : a ∈ trail c x (b :: w)) : P a ↔ P (walk c w x) := by
      change a ∈ insert (step c b (walk c w x)) (trail c x w) at ha
      rcases mem_insert.mp ha with rfl | ha
      · exact (hP (walk c w x) (mem_insert_of_mem (trail_end c x w)) b
          (mem_insert_self _ _)).symm
      · exact ih P (fun u hu d hd => hP u (mem_insert_of_mem hu) d (mem_insert_of_mem hd))
          a ha (walk c w x) (trail_end c x w)
    exact fun a ha d hd => (link a ha).trans (link d hd).symm

theorem trail_card (c : K) (x : Option K) (w : List Bool) :
    (trail c x w).card ≤ w.length + 1 := by
  induction w with
  | nil => simp [trail]
  | cons b w ih =>
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ih 1)

theorem trail_load [Fintype K] {c : K} (hc : c ≠ 0) (z : Option K) (w : List Bool) :
    (univ.filter fun x => z ∈ trail c x w).card ≤ w.length + 1 := by
  induction w with
  | nil =>
    have h : (univ.filter fun x => z ∈ trail c x []) = {z} := by
      ext x
      simp [trail, eq_comm]
    simp [h]
  | cons b w ih =>
    obtain ⟨start, hstart⟩ := (walk_bijective hc (b :: w)).surjective z
    have h : (univ.filter fun x => z ∈ trail c x (b :: w)) ⊆
        insert start (univ.filter fun x => z ∈ trail c x w) := by
      intro x hx
      have hx' := (mem_filter.mp hx).2
      change z ∈ insert (walk c (b :: w) x) (trail c x w) at hx'
      rcases mem_insert.mp hx' with h|h
      · exact mem_insert.mpr (Or.inl ((walk_bijective hc (b :: w)).injective
          (h.symm.trans hstart.symm)))
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact (card_le_card h).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ih 1))

#print axioms Joined.union
#print axioms trail_start
#print axioms trail_end
#print axioms trail_joined
#print axioms trail_card
#print axioms trail_load

end Andreev.Word
