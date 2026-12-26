import Grid.IsolationCountsScreen

/-!
# Proposition 11. Arithmetic accounting on the positive table

The model counts arithmetic operations on integers. A level visit costs
three operations per updated cell by the stencil identity. Array lookup,
comparison and traversal are outside this model. The charge for initial
scanning is included. Volume and placement products skip unit factors.
-/

namespace Grid.Differences
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {n h : ι → ℕ}

def indices (n : ι → ℕ) :=
  Fintype.piFinset fun i => (range (n i)).image Nat.succ

def active (n : ι → ℕ) := univ.filter fun i => 1 < n i

theorem mem_indices : h ∈ indices n ↔ ∀ i, 0 < h i ∧ h i ≤ n i := by
  rw [indices,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  simp only [mem_image,mem_range]
  constructor
  · rintro ⟨j,hj,e⟩
    omega
  · intro hm
    exact ⟨h i - 1,by omega,by omega⟩

theorem capacity (n : ι → ℕ) : (indices n).card = ∏ i, n i := by
  rw [indices,Fintype.card_piFinset]
  exact prod_congr rfl fun _ _ => by rw [card_image_of_injective _ Nat.succ_injective,card_range]

theorem active_volume (hh : h ∈ indices n) :
    ∏ i ∈ active n, h i = ∏ i, h i := by
  apply prod_filter_of_ne
  intro i _ ne
  have := mem_indices.mp hh i
  omega

theorem active_places (hh : h ∈ indices n) :
    ∏ i ∈ active n, (n i-h i+1) = ∏ i, (n i-h i+1) := by
  apply prod_filter_of_ne
  intro i _ ne
  have := mem_indices.mp hh i
  omega

theorem active_pow_le (hn : ∀ i, 0 < n i) :
    2^(active n).card ≤ (indices n).card := by
  rw [capacity,← active_volume (mem_indices.mpr (fun i => ⟨hn i,le_rfl⟩)),
    ← prod_const]
  exact prod_le_prod' fun _ hi => (mem_filter.mp hi).2

theorem active_four (hn : ∀ i, 0 < n i) :
    4^(active n).card ≤ (indices n).card^2 := by
  have he : (4:ℕ) = 2^2 := by decide
  rw [he,← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (active_pow_le hn) _

/-- Count writes at levels 1 through m. The order of these levels
does not affect the count. The algorithm processes them in reverse. -/
def writes (n : ι → ℕ) (i : ι) (m : ℕ) :=
  ∑ j ∈ range m, ((indices n).filter (fun h => h i = j+1)).card

theorem writes_succ (n : ι → ℕ) (i : ι) (m : ℕ) :
    writes n i (m+1) =
      ((indices n).filter (fun h => h i = m+1)).card + writes n i m := by
  rw [writes,writes,sum_range_succ,add_comm]

theorem sweep_writes (n : ι → ℕ) (i : ι) : writes n i (n i) = (indices n).card := by
  let g := fun h : ι → ℕ => h i - 1
  have map : ∀ h ∈ indices n, g h ∈ range (n i) := by
    intro h hh
    have := mem_indices.mp hh i
    rw [mem_range]
    dsimp only [g]; omega
  rw [writes,card_eq_sum_card_fiberwise map]
  apply sum_congr rfl
  intro j _
  congr 1
  ext h
  rw [mem_filter,mem_filter,and_congr_right_iff]
  intro hh
  have := mem_indices.mp hh i
  dsimp only [g]; omega

/-- There are three arrays computed in succession, using the same space. -/
def transformOps (n : ι → ℕ) : ℕ :=
  3 * ∑ i ∈ active n, 3 * writes n i (n i)

theorem transform_ops (n : ι → ℕ) :
    transformOps n = 9*(indices n).card*(active n).card := by
  simp only [transformOps,sweep_writes,sum_const,nsmul_eq_mul,Nat.cast_id]
  ring

/-- Charge one scan, two tables of successive powers, four operations
per active axis and shape for the two products, then a fixed allowance
for initialization, exact scaling and the five final sums. -/
def arithOps (n : ι → ℕ) :=
  Fintype.card ι + 2*(indices n).card +
  (∑ _h ∈ indices n, (4*(active n).card + 16)) + transformOps n

theorem arithmetic_bound [Nonempty ι] (hn : ∀ i, 0 < n i) :
    arithOps n ≤ 32*(Fintype.card ι + (∏ i, n i)*(active n).card) := by
  rw [arithOps,transform_ops,sum_const,nsmul_eq_mul,Nat.cast_id,capacity]
  have hd : 0 < Fintype.card ι := Fintype.card_pos
  by_cases zero : (active n).card = 0
  · have one : ∏ i, n i = 1 := by
      rw [← active_volume (mem_indices.mpr (fun i => ⟨hn i,le_rfl⟩)),
        card_eq_zero.mp zero,prod_empty]
    rw [one,zero]
    omega
  have he : (∏ i, n i) ≤ (∏ i, n i)*(active n).card :=
    Nat.le_mul_of_pos_right _ (by omega)
  nlinarith [Nat.zero_le (∏ i, n i)]


theorem active_le_cells (hn : ∀ i, 0 < n i) :
    (active n).card ≤ (indices n).card :=
  (Nat.lt_two_pow (active n).card).le.trans (active_pow_le hn)

/-- Two tables of powers include exponent zero. Reserve one transform
array, two geometry arrays, an active-axis list and five accumulators. -/
def slots (n : ι → ℕ) :=
  2*((indices n).card+1) + 3*(indices n).card + (active n).card + 5

theorem slots_bound (hn : ∀ i, 0 < n i) : slots n ≤ 13*(∏ i, n i) := by
  have hc : 0 < (indices n).card := card_pos.mpr
    ⟨n,mem_indices.mpr fun i => ⟨hn i,le_rfl⟩⟩
  have ha : (active n).card ≤ (indices n).card := active_le_cells hn
  rw [slots,← capacity n]
  omega

end Grid.Differences

