import Grid.ComplexityEliminate
import Mathlib.Tactic.Ring

/-! # Section 7.2. Polynomial size of all intermediate 2-SAT tests

For a width-two input with m clauses, there are at most 2m signed letters.
They form a fixed alphabet throughout the elimination. Including a blank,
an ordered pair of letters encodes every clause at every step.
-/

namespace Grid.Succinct.Solver
open Finset
open Isolation (Term)
variable {G : Type} [DecidableEq G] {C : Finset (Term G)}
variable {X E : Finset G} {x : G} {t : Term G}

def letters (t : Term G) : Finset (G × Bool) :=
  t.pos.image (fun i => (i,true)) ∪ t.neg.image (fun i => (i,false))

theorem letters_inj : Function.Injective (letters (G := G)) := by
  rintro ⟨P,N⟩ ⟨Q,M⟩ h
  have he (i : G) (b : Bool) : (i,b) ∈ letters (⟨P,N⟩ : Term G) ↔
      (i,b) ∈ letters (⟨Q,M⟩ : Term G) := by rw [h]
  have hp : P = Q := by ext i; simpa [letters] using he i true
  have hn : N = M := by ext i; simpa [letters] using he i false
  rw [hp,hn]

theorem letters_card (t : Term G) : (letters t).card ≤ t.width :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

def alphabet (C : Finset (Term G)) := C.biUnion letters

theorem alphabet_bound (hc : AtMost C 2) : (alphabet C).card ≤ C.card*2 := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ C, 2 := sum_le_sum (fun t ht => (letters_card t).trans (hc _ ht))
    _ = _ := by simp

theorem letters_sub {P N : Finset G} (hp : P ⊆ t.pos) (hn : N ⊆ t.neg)
    (ht : t ∈ C) : letters (⟨P,N⟩ : Term G) ⊆ alphabet C := by
  intro i hi
  refine mem_biUnion.mpr ⟨t,ht,?_⟩
  exact union_subset_union (image_subset_image hp) (image_subset_image hn) hi

theorem step (x : G) (hc : AtMost C 2) :
    AtMost (eliminate x C) 2 ∧ alphabet (eliminate x C) ⊆ alphabet C := by
  have h (t : Term G) (ht : t ∈ eliminate x C) :
      t.width ≤ 2 ∧ letters t ⊆ alphabet C := by
    rcases mem_union.mp ht with h|h
    · have h' := (mem_filter.mp h).1
      exact ⟨hc t h',fun _ hi => mem_biUnion.mpr ⟨t,h',hi⟩⟩
    · obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp h
      obtain ⟨hp,hq⟩ := mem_product.mp hpq
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
      obtain ⟨hs',hsx,_⟩ := mem_filter.mp hs
      obtain ⟨hr',_,hrx⟩ := mem_filter.mp hr
      have hh := hc s hs'
      have hl := hc r hr'
      have hhs := card_erase_add_one hsx
      have hhl := card_erase_add_one hrx
      constructor
      · apply (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)).trans
        unfold Term.width at hh hl
        dsimp only [combine]
        omega
      · have hp := letters_sub (erase_subset x _) Subset.rfl hs'
        have hq := letters_sub Subset.rfl (erase_subset x _) hr'
        rw [show letters (combine ((⟨s.pos.erase x,s.neg⟩ : Term G),⟨r.pos,r.neg.erase x⟩)) =
          letters (⟨s.pos.erase x,s.neg⟩ : Term G) ∪ letters (⟨r.pos,r.neg.erase x⟩ : Term G)
          from by simp [letters,combine,image_union,union_assoc,union_comm,union_left_comm]]
        exact union_subset hp hq
  refine ⟨fun _ ht => (h _ ht).1,?_⟩
  intro i hi
  obtain ⟨t,ht,hh⟩ := mem_biUnion.mp hi
  exact (h _ ht).2 hh

def digits {α : Type} [DecidableEq α] (L : Finset α) :=
  insert (∅ : Finset α) (L.image (fun i => ({i} : Finset α)))

def pairs {α : Type} [DecidableEq α] (L : Finset α) :=
  (digits L ×ˢ digits L).image (fun p => p.1 ∪ p.2)

theorem pairs_mem {α : Type} [DecidableEq α] {L S : Finset α}
    (hs : S ⊆ L) (hc : S.card ≤ 2) : S ∈ pairs L := by
  have he : (∅ : Finset α) ∈ digits L := mem_insert_self ..
  have hi (i : α) (h : i ∈ S) : ({i} : Finset α) ∈ digits L :=
    mem_insert_of_mem (mem_image_of_mem _ (hs h))
  have hd (P Q : Finset α) (hp : P ∈ digits L) (hq : Q ∈ digits L) :
      P ∪ Q ∈ pairs L := mem_image.mpr ⟨(P,Q),mem_product.mpr ⟨hp,hq⟩,rfl⟩
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with hz|ho|ht
  · rw [card_eq_zero.mp hz]
    simpa using hd _ _ he he
  · obtain ⟨i,h⟩ := card_eq_one.mp ho
    have hh := hi i (by simp [h])
    rw [h]
    simpa using hd _ _ hh he
  · obtain ⟨i,j,_,h⟩ := card_eq_two.mp ht
    have hh := hd _ _ (hi i (by simp [h])) (hi j (by simp [h]))
    rw [h]
    simpa using hh

theorem size (hc : AtMost C 2) :
    C.card ≤ ((alphabet C).card+1)^2 := by
  have hs : C.image letters ⊆ pairs (alphabet C) := by
    intro _ hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    exact pairs_mem (fun _ h => mem_biUnion.mpr ⟨_,ht,h⟩) ((letters_card t).trans (hc _ ht))
  have hd : (digits (alphabet C)).card ≤ (alphabet C).card+1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1)
  have hh := card_le_card hs
  rw [card_image_of_injective _ letters_inj] at hh
  apply (hh.trans card_image_le).trans
  rw [card_product,pow_two]
  exact Nat.mul_le_mul hd hd

/-- Count tests on old clauses, attempted residual pairs and final clauses. -/
def work : List G → Finset (Term G) → ℕ
  | [], C => C.card
  | x :: xs, C => 3*C.card + (high x C ×ˢ low x C).card + work xs (eliminate x C)

theorem work_bound (l : List G) (hc : AtMost C 2) :
    let b := ((alphabet C).card+1)^2
    work l C ≤ l.length * (3*b + b*b) + b := by
  dsimp only
  induction l generalizing C with
  | nil => simpa [work] using size hc
  | cons x xs ih =>
    obtain ⟨hw,ha⟩ := step x hc
    let b := ((alphabet C).card+1)^2
    have hb : ((alphabet (eliminate x C)).card+1)^2 ≤ b :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (card_le_card ha) _) _
    have hh : (high x C).card ≤ b :=
      card_image_le.trans ((card_filter_le ..).trans (size hc))
    have hl : (low x C).card ≤ b :=
      card_image_le.trans ((card_filter_le ..).trans (size hc))
    rw [work,card_product,List.length_cons]
    calc
      _ ≤ 3*b + b*b + (xs.length * (3*b + b*b) + b) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (size hc)) (Nat.mul_le_mul hh hl))
          ((ih hw).trans (Nat.add_le_add (Nat.mul_le_mul_left _
            (Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul hb hb))) hb))
      _ = _ := by simp only [b,Nat.succ_eq_add_one]; ring

theorem polynomial (X : Finset G) (hc : AtMost C 2) :
    let b := (C.card*2+1)^2
    (solve X.toList C = true ↔ SatCNF X C) ∧
    work X.toList C ≤ X.card * (3*b + b*b) + b := by
  dsimp only
  have hb := Nat.pow_le_pow_left (Nat.add_le_add_right (alphabet_bound hc) 1) 2
  refine ⟨decide_sat ..,(work_bound _ hc).trans ?_⟩
  rw [length_toList]
  exact Nat.add_le_add (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul hb hb))) hb

end Grid.Succinct.Solver

