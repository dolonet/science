import Grid.ComplexitySatBound

/-! # Section 7.2. Composing the width-two decision procedures

The counts include every attempted SAT test, even if an earlier test
already witnesses failure. At most n² cell pairs are needed
to index all the displacement tests for a figure dictionary.
-/

namespace Grid.Succinct
open Finset Recognition Solver
open Isolation (Term)
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T U : Finset G} {D D' : Finset (Term G)} {t : Term G}

def prune (D : Finset (Term G)) : Finset (Term G) :=
  D.filter (fun t => Disjoint t.pos t.neg)

theorem clean_prune (h : ∀ t ∈ D, t.pos ⊆ X ∧ t.neg ⊆ X) :
    Clean X (prune D) ∧ models X (prune D) = models X D ∧ (prune D).card ≤ D.card := by
  refine ⟨?_,?_,card_filter_le ..⟩
  · intro t ht
    obtain ⟨ht,hd⟩ := mem_filter.mp ht
    exact ⟨(h _ ht).1,(h _ ht).2,hd⟩
  · ext E
    rw [mem_models,mem_models]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨t,ht,hh⟩
      exact ⟨t,(mem_filter.mp ht).1,hh⟩
    · rintro ⟨t,ht,hh⟩
      exact ⟨t,mem_filter.mpr ⟨ht,hh.2.symm.mono_left hh.1⟩,hh⟩

theorem prune_width (h : AtMost D d) : AtMost (prune D) d :=
  fun _ ht => h _ (mem_filter.mp ht).1

def IsFigure (X : Finset G) (f : Finset (Finset G)) :=
  ∃ U ⊆ X, U.Nonempty ∧ f = figure X U

theorem figure_rebase (hu : U.Nonempty) (X : Finset G) (v : G) :
    figure X (shift U v) = figure X U := by
  ext E
  rw [mem_figure (nonempty_shift.mpr hu),mem_figure hu]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨v+u,(shift_shift ..).symm⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u-v,by rw [shift_shift,add_sub_cancel]⟩

theorem figure_search (hc : Clean X D) :
    let E := sample (D.image Term.pos)
    IsFigure X (models X D) ↔ E.Nonempty ∧
      (∀ t ∈ D, t.pos ∪ t.neg = X) ∧ D.image Term.pos = figure X E := by
  dsimp only
  constructor
  · rintro ⟨U,hu,hne,he⟩
    have hu' : U ∈ models X D := he.symm ▸ (mem_figure hne).mpr ⟨hu,0,shift_zero _⟩
    obtain ⟨_,t,ht,_⟩ := mem_models.mp hu'
    have hm := sample_mem (show (D.image Term.pos).Nonempty from ⟨_,mem_image_of_mem _ ht⟩)
    obtain ⟨t',ht',he'⟩ := mem_image.mp hm
    have hs := hc.min_model ht'
    rw [he] at hs
    obtain ⟨_,v,hv⟩ := (mem_figure hne).mp hs
    rw [← he',← hv]
    exact ⟨nonempty_shift.mpr hne, (one_figure hc _ (nonempty_shift.mpr hne)).mp
      (he.trans (figure_rebase hne X v).symm)⟩
  · rintro ⟨hh,h⟩
    have eq := (one_figure hc _ hh).mpr h
    have hd : (D.image Term.pos).Nonempty := by
      by_contra hn
      have he := not_nonempty_iff_eq_empty.mp hn
      simp [sample,he] at hh
    obtain ⟨t,ht,he⟩ := mem_image.mp (sample_mem hd)
    exact ⟨_,by rw [← he]; exact (hc t ht).1,hh,eq⟩

def satBound (n m : ℕ) :=
  let b := ((2+m)*2+1)^2
  n*(3*b+b*b)+b

theorem sat_charge (X : Finset G) (ht : t.width ≤ 2) (hw : AtMost D 2)
    {n m : ℕ} (hn : X.card ≤ n) (hm : D.card ≤ m) :
    work X.toList (force t ∪ D) ≤ satBound n m := by
  have hc := (test_count t D).trans (Nat.add_le_add ht hm)
  have hb := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right 2 hc) 1) 2
  exact (polynomial X (test_width t hw)).2.trans
    (Nat.add_le_add (Nat.mul_le_mul hn
      (Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul hb hb))) hb)

noncomputable def batch (X : Finset G) (D D' : Finset (Term G)) :=
  ∑ t ∈ D, work X.toList (force t ∪ D')

theorem batch_bound (X : Finset G) (h : AtMost D 2) (h' : AtMost D' 2)
    {n m : ℕ} (hn : X.card ≤ n) (hm : D'.card ≤ m) :
    batch X D D' ≤ D.card * satBound n m := by
  calc
    _ ≤ ∑ _ ∈ D, satBound n m := sum_le_sum (fun t ht => sat_charge X (h _ ht) h' hn hm)
    _ = _ := by simp

theorem search_bound (hv : Valid X A B T) (h : AtMost D 2) (h' : AtMost (terms A B T) 2) :
    let m := D.card+X.card
    batch X D (terms A B T) + batch X (terms A B T) D ≤ m * satBound X.card m := by
  have ht : (terms A B T).card ≤ X.card := card_image_le.trans (shifts_bound hv)
  have hd : D.card ≤ D.card+X.card := Nat.le_add_right ..
  have hu : (terms A B T).card ≤ D.card+X.card := ht.trans (Nat.le_add_left ..)
  apply (Nat.add_le_add (batch_bound X h h' le_rfl hu) (batch_bound X h' h le_rfl hd)).trans
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (compare_calls hv D)

theorem dictionary_bound (X : Finset G) (h : AtMost D 2) :
    (∑ z ∈ displacements X, batch (X ∩ shift X (-z)) D (moved D z)) ≤
      X.card^2 * (D.card * satBound X.card D.card) := by
  calc
    _ ≤ ∑ _ ∈ displacements X, D.card * satBound X.card D.card :=
      sum_le_sum fun z _ => batch_bound _ h (moved_width h z)
        (card_le_card (inter_subset_left ..)) card_image_le
    _ = _ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (displacement_bound X)

/-- The calls use the elimination procedure with no SAT oracle. -/
theorem compare_solver (X : Finset G) (D D' : Finset (Term G)) :
    Compare X D D' ↔ (∀ t ∈ D, solve X.toList (force t ∪ D') = false) ∧
      (∀ t ∈ D', solve X.toList (force t ∪ D) = false) := by
  simp only [Compare,← decide_sat, Bool.not_eq_true]

theorem dictionary_solver (X : Finset G) (D : Finset (Term G)) :
    Grid.Dictionary X (models X D) ↔ (∀ t ∈ D, t.pos ≠ ∅) ∧
      ∀ z ∈ displacements X, ∀ t ∈ D,
        solve (X ∩ shift X (-z)).toList (force t ∪ moved D z) = false := by
  rw [figureDict_test]
  simp [mem_models,Term.holds,Finset.subset_empty,← decide_sat,Bool.not_eq_true]

end Grid.Succinct

