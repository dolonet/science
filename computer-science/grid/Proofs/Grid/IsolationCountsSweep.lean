import Grid.IsolationCountsInteger

/-!
# Descending finite differences with a single logical array

The state is a function. Its finite domain of interest is the product of
the positive integer intervals 1..nᵢ. Zero entries outside the lower faces
are implicit. A step at level m overwrites only that level. In particular
it never reads an overwritten entry. Unit axes need no step.
-/

namespace Grid.Differences
open Finset
variable {ι : Type} [DecidableEq ι] {R : Type} [CommRing R]

def writeLevel (i : ι) (m : ℕ) (f : (ι → ℕ) → R) (x : ι → ℕ) : R :=
  if x i = m then diff i (diff i f) x else f x

def sweep (i : ι) : ℕ → ((ι → ℕ) → R) → (ι → ℕ) → R
  | 0, f => f
  | m+1, f => sweep i m (writeLevel i (m+1) f)

theorem write_below (i : ι) (m : ℕ) (f : (ι → ℕ) → R) (x : ι → ℕ) (hx : x i ≤ m) :
    diff i (diff i (writeLevel i (m+1) f)) x = diff i (diff i f) x := by
  have h1 : prev i x i ≤ m := (prev_le i x i).trans hx
  have h2 : prev i (prev i x) i ≤ m := (prev_le i (prev i x) i).trans h1
  unfold diff writeLevel
  rw [if_neg (by omega : x i ≠ m+1),if_neg (by omega : prev i x i ≠ m+1),
    if_neg (by omega : prev i (prev i x) i ≠ m+1)]

theorem sweep_spec (i : ι) (m : ℕ) (f : (ι → ℕ) → R) (x : ι → ℕ) :
    sweep i m f x = if 0 < x i ∧ x i ≤ m then diff i (diff i f) x else f x := by
  induction m generalizing f with
  | zero =>
    rw [sweep,if_neg (by omega)]
  | succ m ih =>
    rw [sweep,ih]
    by_cases h : 0 < x i ∧ x i ≤ m
    · rw [if_pos h,write_below _ _ _ _ h.2,if_pos (by omega)]
    rw [if_neg h,writeLevel]
    by_cases he : x i = m+1
    · rw [if_pos he,if_pos (by omega)]
    rw [if_neg he,if_neg (by omega)]

def ZeroFaces (f : (ι → ℕ) → R) : Prop := ∀ x i, x i = 0 → f x = 0

theorem ZeroFaces.diff {f : (ι → ℕ) → R} (z : ZeroFaces f) (i : ι) :
    ZeroFaces (diff i f) := by
  intro x j hj
  have he : prev i x j = 0 := by unfold prev; split <;> simp [hj]
  rw [Grid.Differences.diff,z x j hj,z _ j he,sub_zero]

theorem ZeroFaces.writeLevel {f : (ι → ℕ) → R} (z : ZeroFaces f) (i : ι) (m : ℕ) :
    ZeroFaces (writeLevel i m f) := by
  intro x j hj
  rw [Grid.Differences.writeLevel,z x j hj,((z.diff i).diff i) x j hj,ite_self]

theorem ZeroFaces.sweep {f : (ι → ℕ) → R} (z : ZeroFaces f) (i : ι) (m : ℕ) :
    ZeroFaces (sweep i m f) := by
  intro x j hj
  rw [sweep_spec,z x j hj,((z.diff i).diff i) x j hj,ite_self]

theorem unit_axis {f : (ι → ℕ) → R} (z : ZeroFaces f) (i : ι)
    (x : ι → ℕ) (hx : x i ≤ 1) : diff i (diff i f) x = f x := by
  have he : prev i x i = 0 := by simp [prev]; omega
  rw [diff,(z.diff i) _ i he,sub_zero,diff,z _ i he,sub_zero]

def execute (n : ι → ℕ) : List ι → ((ι → ℕ) → R) → (ι → ℕ) → R
  | [], f => f
  | i :: l, f => execute n l (if 1 < n i then sweep i (n i) f else f)

theorem execute_spec {n x : ι → ℕ} (l : List ι)
    {f : (ι → ℕ) → R} (z : ZeroFaces f) (hx : x ≤ n) :
    execute n l f x = passes l f x := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [execute,passes]
    by_cases h : 1 < n i
    · rw [if_pos h,ih (z.sweep i _)]
      apply local_passes
      intro y hy
      rw [sweep_spec]
      by_cases hp : 0 < y i
      · rw [if_pos ⟨hp,(hy i).trans (hx i)⟩]
      rw [if_neg (by omega),z y i (by omega),((z.diff i).diff i) y i (by omega)]
    rw [if_neg h,ih z]
    apply local_passes
    exact fun y hy => (unit_axis z i y ((hy i).trans ((hx i).trans (le_of_not_gt h)))).symm

variable [Fintype ι]

theorem prod_zero (x : ι → ℕ) (i : ι) (hx : x i = 0) : ∏ k, x k = 0 :=
  prod_eq_zero (mem_univ i) hx

theorem execute_H (c : R) {n h : ι → ℕ} (hp : ∀ i, 0 < h i) (hh : h ≤ n) :
    execute n univ.toList (fun x => c^(∏ i, x i) - 1) h = H c h := by
  have z : ZeroFaces (fun x : ι → ℕ => c^(∏ i, x i) - 1) := by
    intro x i hx
    simp [prod_zero x i hx]
  rw [execute_spec _ z hh,proposition11 _ _ hp]

theorem execute_G {n h : ι → ℕ} (hp : ∀ i, 0 < h i) (hh : h ≤ n) :
    execute n univ.toList (inputG (∏ i, n i)) h =
      2^((∏ i, n i) - ∏ i, h i) * (Gcount h : ℤ) := by
  have z : ZeroFaces (inputG (∏ i, n i) : (ι → ℕ) → ℤ) := by
    intro x i hx
    simp [inputG,prod_zero x i hx]
  rw [execute_spec _ z hh,integer_black _ _ hp (prod_le_prod' fun i _ => hh i)]

end Grid.Differences

