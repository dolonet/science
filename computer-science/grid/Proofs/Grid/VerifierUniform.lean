import Grid.VerifierLayout

/-! Running the same verifier on a list of side lengths, a bit array indexed
by binary support addresses, a little-endian budget and indexed records. -/
namespace Grid.Verifier.Loop
open Finset
variable {d n N r k : ℕ}

/-- Three operations per digit: read the side, divide or take the remainder,
then advance the digit pointer or add one to the final digit. -/
def digit : {d : ℕ} → (Fin d → ℤ) → ℕ → Fin d → ℤ × ℕ
  | 0, _, _, i => Fin.elim0 i
  | _+1, h, x, i => Fin.cases (((x % (h 0).toNat : ℕ) + (1 : ℤ)),3)
      (fun j => let v := digit (h ∘ Fin.succ) (x/(h 0).toNat) j
                (v.1,v.2+3)) i

theorem digit_spec (h : Fin d → ℤ) (x : ℕ) (i : Fin d) :
    digit h x i = (coords h x i,3*(i.val+1)) := by
  induction d generalizing x with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [digit,coords]
    · simp only [digit,coords,Fin.cases_succ,ih,Fin.val_succ]
      simp [Nat.mul_add]

def indexed (h : Fin d → ℤ) (b : Fin k → Bool) (f : Fin N → Bool)
    (w : Fin r → Slot n → Bool) : Arrays d n N r k where
  coord u i := (digit h u.val i).1
  address e i := e.val.testBit i.val
  truth := f
  rules := w
  budget := b

/-- Coordinates are materialized once. The additional unit per digit
writes the result to its cell in the array. -/
def setup (h : Fin d → ℤ) (n : ℕ) :=
  ∑ x : Fin n, ∑ i : Fin d, ((digit h x.val i).2+1)

theorem setup_bound (h : Fin d → ℤ) (n : ℕ) :
    setup h n ≤ n*(d*(3*d+1)) := by
  calc
    _ ≤ ∑ _x : Fin n, ∑ _i : Fin d, (3*d+1) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro i _
      rw [digit_spec]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ i.isLt) 1
    _ = _ := by simp

/-- Direct evaluation on an indexed table. A pixel operation is a single
bit extraction from the row index. Input arrays are addressed by indices.
The comparison of a record count to the number of rows is metered too. -/
def verifyIndexed (h : Fin d → ℤ) (full : Bool) (b : Fin k → Bool)
    (f : Fin N → Bool) (w : Fin r → Slot n → Bool) :=
  let v := metered (indexed h b f w) full
  (v.1,setup h n + v.2)

theorem indexed_cost (h : Fin d → ℤ) (full : Bool) (b : Fin k → Bool)
    (f : Fin N → Bool) (w : Fin r → Slot n → Bool) :
    (verifyIndexed h full b f w).2 ≤ n*(d*(3*d+1)) + (7*work d n N N k+1) :=
  Nat.add_le_add (setup_bound h n) (metered_bound _ _)

variable {h : Fin d → ℤ}
noncomputable def meaning (hh : ∀ i, 1 ≤ h i) (f : Fin (2^volume h) → Bool) :
    Address (screen h) → Bool := f ∘ (layout hh).row.symm

theorem indexed_eq (hh : ∀ i, 1 ≤ h i) (b : Fin k → Bool)
    (f : Fin (2^volume h) → Bool) (w : Fin r → Slot (volume h) → Bool) :
    indexed h b f w = (layout hh).entries b (meaning hh f) w := by
  unfold indexed Layout.entries
  congr 1
  · funext i j
    rw [digit_spec]
    rfl
  · funext e i
    change e.val.testBit i.val = decide ((cellMap hh i).val ∈
      (rowSupport (cellMap hh) e).val)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,row_mem]
  · funext i
    simp [meaning]

theorem indexed_correct (hh : ∀ i, 1 ≤ h i) (full : Bool) (b : Fin k → Bool)
    (f : Fin (2^volume h) → Bool) :
    represents (screen h) full (meaning hh f) (Complexity.Projection.value b) ↔
      ∃ r ≤ 2^volume h, ∃ w : Fin r → Slot (volume h) → Bool,
       (verifyIndexed h full b f w).1 = true := by
  have hx : (screen h).Nonempty := ⟨1,mem_screen.mpr fun i => ⟨le_rfl,hh i⟩⟩
  rw [(layout hh).uniform_verifier b (meaning hh f) hx full]
  simp only [verifyIndexed,metered_eq,indexed_eq hh]

theorem side_le (hh : ∀ i, 1 ≤ h i) (i : Fin d) : h i ≤ (volume h : ℤ) := by
  have hp : ∀ j ∈ (univ : Finset (Fin d)), 1 ≤ (h j).toNat :=
    fun j _ => Int.toNat_le_toNat (hh j)
  have he : (h i).toNat ≤ volume h := single_le_prod' hp (mem_univ i)
  have ht := Int.toNat_of_nonneg (show 0 ≤ h i from le_trans (by decide : (0:ℤ) ≤ 1) (hh i))
  exact ht ▸ (Int.ofNat_le.mpr he)

/-- The signed coordinate inputs and differences fit in a word spanning
the interval from minus the number of cells to the number of cells. -/
theorem coordinate_bound (hh : ∀ i, 1 ≤ h i) (i : Fin d) (x : ℕ) :
    1 ≤ (digit h x i).1 ∧ (digit h x i).1 ≤ (volume h : ℤ) := by
  rw [digit_spec]
  have hw := mem_screen.mp (coords_mem hh x) i
  exact ⟨hw.1,hw.2.trans (side_le hh i)⟩

end Grid.Verifier.Loop
