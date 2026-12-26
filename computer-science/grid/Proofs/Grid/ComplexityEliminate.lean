import Grid.ComplexityTwoSAT

/-!
# Section 7.2. A decision procedure for the SAT tests

Each term is a forbidden partial assignment. Projection onto the remaining
variables keeps the clauses not using x and forbids every pair of residual
assignments that separately rule out x = true and x = false.
-/

namespace Grid.Succinct.Solver
open Finset
open Isolation (Term)
variable {G : Type} [DecidableEq G] {C : Finset (Term G)}
variable {X E : Finset G} {x : G} {t : Term G}

def fixed (x : G) (C : Finset (Term G)) :=
  C.filter (fun t => x ∉ t.pos ∧ x ∉ t.neg)

def high (x : G) (C : Finset (Term G)) :=
  (C.filter (fun t => x ∈ t.pos ∧ x ∉ t.neg)).image
    (fun t => (⟨t.pos.erase x,t.neg⟩ : Term G))

def low (x : G) (C : Finset (Term G)) :=
  (C.filter (fun t => x ∉ t.pos ∧ x ∈ t.neg)).image
    (fun t => (⟨t.pos,t.neg.erase x⟩ : Term G))

def combine (p : Term G × Term G) : Term G :=
  ⟨p.1.pos ∪ p.2.pos,p.1.neg ∪ p.2.neg⟩

def eliminate (x : G) (C : Finset (Term G)) :=
  fixed x C ∪ (high x C ×ˢ low x C).image combine

def Bad (C : Finset (Term G)) (E : Finset G) := ∃ t ∈ C, t.holds E

theorem bad_union (C D : Finset (Term G)) (E : Finset G) :
    Bad (C ∪ D) E ↔ Bad C E ∨ Bad D E := by
  simp only [Bad,mem_union,or_and_right,exists_or]

theorem bad_product (C D : Finset (Term G)) (E : Finset G) :
    Bad ((C ×ˢ D).image combine) E ↔ Bad C E ∧ Bad D E := by
  have hc (p q : Term G) : (combine (p,q)).holds E ↔ p.holds E ∧ q.holds E := by
    simp only [Term.holds,combine,union_subset_iff,Finset.disjoint_union_left]
    exact and_and_and_comm
  constructor
  · rintro ⟨t,ht,hh⟩
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    obtain ⟨a,b⟩ := (hc p q).mp hh
    exact ⟨⟨p,hp,a⟩,q,hq,b⟩
  · rintro ⟨⟨p,hp,a⟩,q,hq,b⟩
    exact ⟨_,mem_image_of_mem combine (mem_product.mpr ⟨hp,hq⟩ :
      (p,q) ∈ C ×ˢ D),(hc p q).mpr ⟨a,b⟩⟩

theorem bad_high (x : G) (C : Finset (Term G)) (E : Finset G) :
    Bad C (insert x E) ↔ Bad (fixed x C) E ∨ Bad (high x C) E := by
  constructor
  · rintro ⟨t,ht,hp,hn⟩
    have hu : x ∉ t.neg := fun h => disjoint_left.mp hn h (mem_insert_self ..)
    have hd : Disjoint t.neg E :=
      disjoint_left.mpr fun _ h h' => disjoint_left.mp hn h (mem_insert_of_mem h')
    by_cases h : x ∈ t.pos
    · refine Or.inr ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨ht,h,hu⟩),?_,hd⟩
      intro i hi
      have hh := mem_erase.mp hi
      exact (mem_insert.mp (hp hh.2)).resolve_left hh.1
    · refine Or.inl ⟨t,mem_filter.mpr ⟨ht,h,hu⟩,?_,hd⟩
      intro i hi
      exact (mem_insert.mp (hp hi)).resolve_left (fun e => h (e ▸ hi))
  · rintro (⟨t,ht,hp,hn⟩|⟨t,ht,hh⟩)
    · obtain ⟨ht,_,hu⟩ := mem_filter.mp ht
      refine ⟨t,ht,hp.trans (subset_insert ..),disjoint_left.mpr ?_⟩
      intro i hi h
      rcases mem_insert.mp h with rfl|h
      · exact hu hi
      · exact disjoint_left.mp hn hi h
    · obtain ⟨t,hu0,rfl⟩ := mem_image.mp ht
      obtain ⟨ht,_,hu⟩ := mem_filter.mp hu0
      refine ⟨t,ht,?_,disjoint_left.mpr ?_⟩
      · intro i hi
        by_cases h : i = x
        · exact mem_insert.mpr (Or.inl h)
        · exact mem_insert_of_mem (hh.1 (mem_erase.mpr ⟨h,hi⟩))
      · intro i hi h
        rcases mem_insert.mp h with rfl|h
        · exact hu hi
        · exact disjoint_left.mp hh.2 hi h

theorem bad_low (hx : x ∉ E) :
    Bad C E ↔ Bad (fixed x C) E ∨ Bad (low x C) E := by
  constructor
  · rintro ⟨t,ht,hp,hn⟩
    have hu : x ∉ t.pos := fun h => hx (hp h)
    by_cases h : x ∈ t.neg
    · refine Or.inr ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨ht,hu,h⟩),hp,disjoint_left.mpr ?_⟩
      exact fun _ hi he => disjoint_left.mp hn (mem_erase.mp hi).2 he
    · exact Or.inl ⟨t,mem_filter.mpr ⟨ht,hu,h⟩,hp,hn⟩
  · rintro (⟨t,ht,hh⟩|⟨t,ht,hh⟩)
    · exact ⟨t,(mem_filter.mp ht).1,hh⟩
    · obtain ⟨t,hu0,rfl⟩ := mem_image.mp ht
      refine ⟨t,(mem_filter.mp hu0).1,hh.1,disjoint_left.mpr ?_⟩
      intro i hi he
      exact disjoint_left.mp hh.2 (mem_erase.mpr ⟨fun e => hx (e ▸ he),hi⟩) he

theorem project (hx : x ∉ E) :
    Bad (eliminate x C) E ↔ Bad C (insert x E) ∧ Bad C E := by
  rw [eliminate,bad_union,bad_product,bad_high, bad_low (C := C) hx,or_and_left]

theorem eliminate_iff {Y : Finset G} (hx : x ∉ Y) :
    SatCNF (insert x Y) C ↔ SatCNF Y (eliminate x C) := by
  have hb (Y : Finset G) (D : Finset (Term G)) :
      SatCNF Y D ↔ ∃ E ⊆ Y, ¬Bad D E := by simp [Bad,SatCNF]
  rw [hb,hb]
  constructor
  · rintro ⟨E,hE,he⟩
    refine ⟨E.erase x,?_,fun h => ?_⟩
    · intro i hi
      have hh := mem_erase.mp hi
      exact (mem_insert.mp (hE hh.2)).resolve_left hh.1
    · have hp := (project (not_mem_erase x E)).mp h
      by_cases h : x ∈ E
      · exact he (by simpa [insert_erase h] using hp.1)
      · exact he (by simpa [erase_eq_of_not_mem h] using hp.2)
  · rintro ⟨E,hE,he⟩
    have hp := project (C := C) (show x ∉ E from fun h => hx (hE h))
    by_cases h : Bad C E
    · exact ⟨insert x E,insert_subset_insert _ hE,fun hh => he (hp.mpr ⟨hh,h⟩)⟩
    · exact ⟨E,hE.trans (subset_insert ..),h⟩

def solve : List G → Finset (Term G) → Bool
  | [], C => decide (∀ t ∈ C, t.pos ≠ ∅)
  | x :: xs, C => solve xs (eliminate x C)

theorem solve_iff (l : List G) (h : l.Nodup) (C : Finset (Term G)) :
    solve l C = true ↔ SatCNF l.toFinset C := by
  induction l generalizing C with
  | nil => simp [solve,SatCNF,Term.holds,Finset.subset_empty]
  | cons x xs ih =>
    obtain ⟨hx,hh⟩ := List.nodup_cons.mp h
    rw [solve,ih hh,List.toFinset_cons]
    exact (eliminate_iff (by simpa using hx)).symm

theorem decide_sat (X : Finset G) (C : Finset (Term G)) :
    solve X.toList C = true ↔ SatCNF X C := by
  simpa using solve_iff X.toList X.nodup_toList C

end Grid.Succinct.Solver

