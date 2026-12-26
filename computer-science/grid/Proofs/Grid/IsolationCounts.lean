import Grid.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Proposition 11. Inverting the two margins on every axis

A size vector has natural entries. The initial arrays vanish on the
coordinate hyperplanes. At a boundary the predecessor stays at zero.
All sums are finite. The inversion is valid over any commutative ring.
-/

namespace Grid.Differences
open Finset
variable {ι : Type} [DecidableEq ι]
variable {R : Type} [CommRing R]

def prev (i : ι) (h : ι → ℕ) (j : ι) : ℕ := if j = i then h j - 1 else h j

def diff (i : ι) (f : (ι → ℕ) → R) (h : ι → ℕ) : R := f h - f (prev i h)

def passes : List ι → ((ι → ℕ) → R) → (ι → ℕ) → R
  | [], f => f
  | i :: l, f => passes l (diff i (diff i f))

theorem stencil (i : ι) (f : (ι → ℕ) → R) (h : ι → ℕ) :
    diff i (diff i f) h = f h - 2*f (prev i h) + f (prev i (prev i h)) := by
  unfold diff
  ring

theorem prev_le (i : ι) (h : ι → ℕ) : prev i h ≤ h := by
  intro j
  unfold prev
  split
  · exact Nat.sub_le _ _
  · exact le_rfl

/-- It is enough to know the input table on the finite down-set of the
requested box. -/
theorem local_passes (l : List ι) (f g : (ι → ℕ) → R) (h : ι → ℕ)
    (eq : ∀ x ≤ h, f x = g x) : passes l f h = passes l g h := by
  induction l generalizing f g with
  | nil => exact eq h le_rfl
  | cons i l ih =>
    rw [passes,passes]
    apply ih
    intro x hx
    have hu := (prev_le i x).trans hx
    unfold diff
    rw [eq x hx, eq _ hu,eq _ ((prev_le i _).trans hu)]

/-- Count a pair of margins for an interval of length t in one of length n. -/
def ramp (R : Type) [CommRing R] (n t : ℕ) : R := ((n + 1 - t : ℕ) : R)

theorem one_axis (n t : ℕ) (ht : 0 < t) :
    ramp R n t - ramp R (n-1) t = if t ≤ n then 1 else 0 := by
  unfold ramp
  split
  · rw [show n + 1 - t = (n-1+1-t) + 1 by omega, Nat.cast_add,Nat.cast_one]
    ring
  · rw [show n + 1 - t = 0 by omega, show n-1+1-t = 0 by omega]
    simp

theorem two_margins (n t : ℕ) (ht : 0 < t) :
    (ramp R n t - ramp R (n-1) t) -
    (ramp R (n-1) t - ramp R (n-1-1) t) = if n = t then 1 else 0 := by
  rw [one_axis n t ht,one_axis (n-1) t ht]
  split_ifs <;> first | omega | simp

variable [Fintype ι]

def factor (R : Type) [CommRing R] (s : Finset ι) (h t : ι → ℕ) (i : ι) : R :=
  if i ∈ s then ramp R (h i) (t i) else if h i = t i then 1 else 0

def kernel (R : Type) [CommRing R] (s : Finset ι) (t h : ι → ℕ) : R :=
  ∏ i, factor R s h t i

theorem split_kernel (s : Finset ι) (i : ι) (h t : ι → ℕ)
    (x : ι → ℕ) (same : ∀ j, j ≠ i → x j = h j) :
    kernel R (insert i s) t x =
    ramp R (x i) (t i) * ∏ j ∈ univ.erase i, factor R s h t j := by
  unfold kernel
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [factor]
  · apply prod_congr rfl
    intro j hj
    have ne := (mem_erase.mp hj).1
    simp [factor,ne,same j ne]

theorem remove_axis (s : Finset ι) (i : ι) (h t : ι → ℕ) (hi : i ∉ s)
    (ht : 0 < t i) :
    diff i (diff i (kernel R (insert i s) t)) h = kernel R s t h := by
  have sm : ∀ j, j ≠ i → prev i h j = h j := fun j ne => by simp [prev,ne]
  have sm' : ∀ j, j ≠ i → prev i (prev i h) j = h j := fun j ne => by simp [prev,ne]
  unfold diff
  rw [split_kernel s i h t h (fun _ _ => rfl),split_kernel s i h t _ sm,
    split_kernel s i h t _ sm', ← sub_mul, ← sub_mul, ← sub_mul]
  simp only [prev,if_true]
  rw [two_margins (R := R) (h i) (t i) ht]
  unfold kernel
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp [factor,hi]

theorem delta_kernel (t h : ι → ℕ) :
    kernel R ∅ t h = if h = t then 1 else 0 := by
  split
  · next eq =>
    subst t
    exact prod_eq_one fun i _ => by simp [factor]
  · next ne =>
    obtain ⟨i,hi⟩ : ∃ i, h i ≠ t i := by
      by_contra bad
      exact ne (funext fun i => by by_contra hn; exact bad ⟨i,hn⟩)
    exact prod_eq_zero (mem_univ i) (by simp [factor,hi])


def accumulated (S : Finset (ι → ℕ)) (H : (ι → ℕ) → R)
    (s : Finset ι) (h : ι → ℕ) : R := ∑ t ∈ S, kernel R s t h * H t

theorem step (S : Finset (ι → ℕ)) (H : (ι → ℕ) → R)
    (pos : ∀ t ∈ S, ∀ i, 0 < t i)
    (s : Finset ι) (i : ι) (hi : i ∉ s) :
    diff i (diff i (accumulated S H (insert i s))) = accumulated S H s := by
  funext h
  unfold diff accumulated
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro t ht
  rw [← sub_mul,← sub_mul,← sub_mul]
  exact congrArg (· * H t) (remove_axis s i h t hi (pos t ht i))

theorem all_steps (S : Finset (ι → ℕ)) (H : (ι → ℕ) → R)
    (pos : ∀ t ∈ S, ∀ i, 0 < t i) (l : List ι) (hn : l.Nodup) :
    passes l (accumulated S H l.toFinset) = accumulated S H ∅ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,passes,step S H pos _ _ (by simpa using hi),ih hl]

/-- Proposition 11, first formula. The premise boxes is the decomposition
of labellings by the size of their exact occupied box, counting the two
empty margins along every coordinate. -/
theorem invert (S : Finset (ι → ℕ)) (H F : (ι → ℕ) → R)
    (pos : ∀ t ∈ S, ∀ i, 0 < t i) (h : ι → ℕ) (hh : h ∈ S)
    (boxes : ∀ x ≤ h, F x = ∑ t ∈ S, (∏ i, ramp R (x i) (t i)) * H t) :
    passes univ.toList F h = H h := by
  rw [local_passes _ _ (accumulated S H (univ.toList.toFinset)) h (by
    intro x hx
    rw [boxes x hx]
    simp [accumulated,kernel,factor]), all_steps S H pos _ (nodup_toList _)]
  unfold accumulated
  simp only [delta_kernel,ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq, if_pos hh]

end Grid.Differences

