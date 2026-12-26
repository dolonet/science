import Grid.SignedHornTests

/-! Charges for the full scans in the Horn procedure. Membership in a list
of length r is charged r equality tests. Each clause inspection charges for
its control tests as well. These are counts of scan operations. -/

namespace Grid.SignedHorn
open Finset Succinct
open Isolation (Term)

variable {G : Type} [DecidableEq G] {C : Finset (Term G)}
variable {X E : Finset G} {n m w : ℕ}

/-- A propagation round scans every cell, every body and its potential head.
The last two charges account for merging the retained cells and visiting X. -/
def roundWork (X : Finset G) (C : Finset (Term G)) (E : Finset G) : ℕ :=
  X.card*((∑ t ∈ C, (t.pos.card*E.card+t.neg.card+2))+E.card+1)

def roundBound (n m w : ℕ) : ℕ := n*(m*(w*n+w+2)+n+1)

theorem round_work_bound (hX : X.card ≤ n) (hC : C.card ≤ m)
    (hE : E.card ≤ n) (hw : AtMost C w) : roundWork X C E ≤ roundBound n m w := by
  have hsum : (∑ t ∈ C, (t.pos.card*E.card+t.neg.card+2)) ≤ m*(w*n+w+2) := by
    calc
      _ ≤ C.card*(w*n+w+2) := by
        apply sum_le_card_nsmul
        intro t ht
        have hwidth := hw t ht
        unfold Term.width at hwidth
        have hpos : t.pos.card ≤ w := by omega
        have hneg : t.neg.card ≤ w := by omega
        exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hpos hE) hneg) 2
      _ ≤ _ := Nat.mul_le_mul_right _ hC
  exact Nat.mul_le_mul hX (Nat.add_le_add_right (Nat.add_le_add hsum hE) 1)

/-- The final clause scan tests positive and negative memberships. -/
def finalWork (C : Finset (Term G)) (E : Finset G) : ℕ :=
  ∑ t ∈ C, (t.width*E.card+1)

theorem final_work_bound (hC : C.card ≤ m) (hE : E.card ≤ n) (hw : AtMost C w) :
    finalWork C E ≤ m*(w*n+1) := by
  calc
    _ ≤ C.card*(w*n+1) := sum_le_card_nsmul _ _ _ (fun t ht =>
      Nat.add_le_add_right (Nat.mul_le_mul (hw t ht) hE) 1)
    _ ≤ _ := Nat.mul_le_mul_right _ hC

/-- Count a full scan for each round, along the actual saturation states. -/
def propagationWork (X : Finset G) (C : Finset (Term G)) : ℕ → ℕ
  | 0 => 0
  | k+1 => propagationWork X C k + roundWork X C (closure X C k)+1

theorem propagation_work_bound (hX : X.card ≤ n) (hC : C.card ≤ m) (hw : AtMost C w)
    (k : ℕ) : propagationWork X C k ≤ k*(roundBound n m w+1) := by
  induction k with
  | zero => simp [propagationWork]
  | succ k ih =>
    have h := round_work_bound (X:=X) (C:=C) hX hC
      ((card_le_card (closure_subset X C k)).trans hX) hw
    simp only [propagationWork,Nat.succ_mul]
    omega

def work (X : Finset G) (C : Finset (Term G)) : ℕ :=
  propagationWork X C X.card + finalWork C (closure X C X.card)

def workBound (n m w : ℕ) : ℕ := n*(roundBound n m w+1)+m*(w*n+1)

theorem work_bound (hX : X.card ≤ n) (hC : C.card ≤ m) (hw : AtMost C w) :
    work X C ≤ workBound n m w :=
  Nat.add_le_add ((propagation_work_bound hX hC hw X.card).trans (Nat.mul_le_mul_right _ hX))
    (final_work_bound hC ((card_le_card (closure_subset X C X.card)).trans hX) hw)

theorem dual_width (hw : AtMost C w) : AtMost (dual X C) w := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  exact (Nat.add_le_add_right (card_le_card (inter_subset_left ..)) _).trans
    (by simpa [Term.width,Nat.add_comm] using hw u (mem_filter.mp hu).1)

theorem dual_card (X : Finset G) (C : Finset (Term G)) : (dual X C).card ≤ C.card :=
  card_image_le.trans (card_filter_le _ _)

/-- The propagation and final scans of the dual test have the same bound
after restricting and complementing the clauses. -/
theorem dual_work_bound (hX : X.card ≤ n) (hC : C.card ≤ m) (hw : AtMost C w) :
    work X (dual X C) ≤ workBound n m w :=
  work_bound hX ((dual_card X C).trans hC) (dual_width hw)

def signedWork (kind : Kind) (X : Finset G) (C : Finset (Term G)) : ℕ :=
  match kind with
  | .horn => work X C
  | .dualHorn => work X (dual X C)

theorem signed_work_bound (kind : Kind) (hX : X.card ≤ n) (hC : C.card ≤ m)
    (hw : AtMost C w) : signedWork kind X C ≤ workBound n m w := by
  cases kind
  · exact work_bound hX hC hw
  · exact dual_work_bound hX hC hw

private theorem forced_width {t : Term G} (h : 1 ≤ w) (hC : AtMost C w) :
    AtMost (force t ∪ C) w := by
  intro q hq
  rcases mem_union.mp hq with hq | hq
  · exact (force_unit t q hq).trans h
  · exact hC q hq

/-- One implication family performs one SAT test per source term. -/
theorem comparison_work {D D' : Finset (Term G)} (kind : Kind)
    (hX : X.card ≤ n) (hm : D'.card ≤ m) (hw : 1 ≤ w)
    (h : AtMost D w) (h' : AtMost D' w) :
    (∑ t ∈ D, signedWork kind X (force t ∪ D')) ≤ D.card * workBound n (m+w) w := by
  apply sum_le_card_nsmul
  intro t ht
  have hc := (test_count t D').trans (Nat.add_le_add (h t ht) hm)
  exact signed_work_bound kind hX (by simpa [Nat.add_comm] using hc) (forced_width hw h')

/-- Checking all displacements multiplies the implication work bound by at
most the number of ordered pairs of cells. -/
theorem translation_work [AddCommGroup G] {D : Finset (Term G)} (kind : Kind)
    (hw : 1 ≤ w) (h : AtMost D w) :
    (∑ z ∈ displacements X,
      ∑ t ∈ D, signedWork kind (X ∩ shift X (-z)) (force t ∪ moved D z)) ≤
      X.card^2 * (D.card * workBound X.card (D.card+w) w) := by
  calc
    _ ≤ ∑ _z ∈ displacements X, D.card * workBound X.card (D.card+w) w :=
      sum_le_sum (fun z _ => comparison_work kind (card_le_card (inter_subset_left ..))
        card_image_le hw h (moved_width h z))
    _ = (displacements X).card*(D.card*workBound X.card (D.card+w) w) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (displacement_bound X)

end Grid.SignedHorn
