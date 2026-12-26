import Grid.IsolationCountsCost

/-!
# Width of every intermediate transform entry

We bound the value after any list of distinct axes, including any prefix
of a complete run. The same factor four controls a partial sweep. For the
scaled table, the absolute initial entry is already at most 3^n.
-/

namespace Grid.Differences
open Finset
variable {ι : Type} [DecidableEq ι] {n : ι → ℕ} {f : (ι → ℕ) → ℤ} {M : ℤ}

def Bounded (n : ι → ℕ) (f : (ι → ℕ) → ℤ) (M : ℤ) := ∀ x ≤ n, |f x| ≤ M

theorem Bounded.sweep {i : ι} {m : ℕ} (h : Bounded n f M) :
    Bounded n (sweep i m f) (4*M) := by
  intro x hx
  have hx' := (prev_le i x).trans hx
  have hx'' := (prev_le i _).trans hx'
  have a := abs_le.mp (h x hx)
  have b := abs_le.mp (h _ hx')
  have c := abs_le.mp (h _ hx'')
  rw [sweep_spec,stencil,abs_le]
  split <;> constructor <;> omega

theorem execute_bound (l : List ι) (hl : l.Nodup) (h : Bounded n f M) :
    Bounded n (execute n l f) (4^(l.toFinset.filter (fun i => 1 < n i)).card * M) := by
  induction l generalizing f M with
  | nil => simpa [execute] using h
  | cons i l ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hl
    rw [execute,List.toFinset_cons]
    by_cases hi : 1 < n i
    · have hnot : i ∉ l.toFinset.filter (fun j => 1 < n j) := by simp [hne]
      rw [if_pos hi,filter_insert,if_pos hi,card_insert_of_not_mem hnot,pow_succ,mul_assoc]
      exact ih hnd h.sweep
    rw [if_neg hi,filter_insert,if_neg hi]
    exact ih hnd h

variable [Fintype ι]

theorem initial_bound (n : ι → ℕ) (c : ℤ) (hl : 1 ≤ c) (hu : c ≤ 3) :
    Bounded n (fun x => c^(∏ i, x i) - 1) (3^(indices n).card) := by
  intro x hx
  have hm : (∏ i, x i) ≤ (indices n).card := by
    rw [capacity]
    exact prod_le_prod' fun i _ => hx i
  have lo := one_le_pow_of_one_le hl (∏ i, x i)
  have up : c^(∏ i, x i) ≤ (3:ℤ)^(indices n).card :=
    (pow_le_pow_left (by omega) hu _).trans (pow_le_pow_right (by decide) hm)
  dsimp only
  rw [abs_le]
  constructor <;> omega

theorem scaled_bound (n : ι → ℕ) :
    Bounded n (inputG (indices n).card) (3^(indices n).card) := by
  intro x hx
  let m := ∏ i, x i
  let N := (indices n).card
  have hm : m ≤ N := by
    dsimp only [N,m]
    rw [capacity]
    exact prod_le_prod' fun i _ => hx i
  have lo : (2:ℤ)^N ≤ 3^m * 2^(N-m) := by
    have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left (by decide : (0:ℤ) ≤ 2) (by decide : (2:ℤ) ≤ 3) m)
      (by positivity : 0 ≤ (2:ℤ)^(N-m))
    rw [← pow_add,Nat.add_sub_of_le hm] at h
    exact h
  have up : (3:ℤ)^m * 2^(N-m) ≤ 3^N := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left (by decide : (0:ℤ) ≤ 2) (by decide : (2:ℤ) ≤ 3) (N-m))
      (by positivity : 0 ≤ (3:ℤ)^m)
    rw [← pow_add,Nat.add_sub_of_le hm] at h
    exact h
  change |(3:ℤ)^m*2^(N-m)-2^N| ≤ 3^N
  rw [abs_of_nonneg (sub_nonneg.mpr lo)]
  exact (sub_le_self _ (by positivity)).trans up


/-- Every distinct-axis prefix, in any order, obeys the same linear bit cap. -/
theorem bits (hn : ∀ i, 0 < n i) (l : List ι) (hl : l.Nodup)
    (h : Bounded n f (3^(indices n).card)) :
    Bounded n (execute n l f) (2^(4*(indices n).card)) := by
  intro x hx
  let N := (indices n).card
  let q := (l.toFinset.filter (fun i => 1 < n i)).card
  have he : q ≤ N := le_trans (card_le_card (show l.toFinset.filter
      (fun i => 1 < n i) ⊆ active n from fun i hi =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)) (active_le_cells hn)
  apply (execute_bound l hl h x hx).trans
  change (4:ℤ)^q * 3^N ≤ 2^(4*N)
  calc
    _ ≤ (4:ℤ)^N * 4^N := mul_le_mul
      (pow_le_pow_right (by decide) he)
      (pow_le_pow_left (by decide) (by decide) _) (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow,pow_mul]; norm_num

end Grid.Differences

