import Grid.ScanEngine

/-! A uniform bound for all possible propagation calls, even in a
temporary frame that has not passed the candidate tests. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost SignedHorn
open Isolation (Term)
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {D : Finset (Term G)}

theorem small_field (hc : Clean X D) (r : Frame X D) (i : Slot) (s : Side) :
    (Mask.eval r.decode (.field i s)).card ≤ X.card := by
  rw [field_eq,shift_card]
  exact card_le_card (source_subset hc r i s)

theorem row_width (hc : Clean X D) (r : Frame X D) (i : Slot) :
    (r.decode.i i).width ≤ 2*X.card := by
  rw [two_mul]
  exact Nat.add_le_add (small_field hc r i .pos) (small_field hc r i .neg)

theorem input_width (hc : Clean X D) : AtMost D (2*X.card) := by
  intro t ht
  rw [two_mul]
  exact Nat.add_le_add (card_le_card (hc _ ht).1) (card_le_card (hc _ ht).2.1)

theorem family_width (hc : Clean X D) (r : Frame X D) (f : Family) :
    AtMost (f.eval r.decode).2 (2*X.card) := by
  cases f with
  | original => exact input_width hc
  | translated => exact moved_width (input_width hc) _
  | proposed =>
    intro t ht
    change t ∈ terms _ _ _ at ht
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    simp only [Term.width,shift_card,two_mul]
    exact Nat.add_le_add (small_field hc r .a .pos) (small_field hc r .b .neg)

theorem constraint_budget (hc : Clean X D) (r : Frame X D) (f : Family) :
    (constraints r f).card ≤ 2*X.card + fan X D ∧
    AtMost (constraints r f) (2*X.card+1) := by
  constructor
  · apply (test_count ..).trans
    apply Nat.add_le_add (row_width hc r .t)
    rw [← row_translate]
    apply card_image_le.trans
    have := row_bound r f.source
    rw [pow_two] at this
    unfold fan
    omega
  · intro t ht
    rcases mem_union.mp ht with h|h
    · exact (force_unit _ _ h).trans (Nat.le_add_left _ _)
    · exact (family_width hc _ _ _ h).trans (Nat.le_succ _)

theorem propagation_bound (hc : Clean X D) (r : Frame X D) (f : Family) (k : Kind) :
    signedWork k (domain r f) (constraints r f) ≤
      workBound X.card (2*X.card+fan X D) (2*X.card+1) :=
  signed_work_bound k (card_le_card (domain_sub ..)) (constraint_budget hc r f).1
    (constraint_budget hc r f).2

end Grid.Scan
