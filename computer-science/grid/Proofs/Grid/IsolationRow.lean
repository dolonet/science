import Grid.IsolationIntersections
import Grid.IsolationLong

/-!
# Section 5.2. Exact row counts

A row can have any number of extra unit axes. The variable N in this
file denotes its diameter, so the number of cells is N+1.
-/

namespace Grid.Row
open Finset Longitudinal Classes
variable {ι : Type} [Fintype ι] [DecidableEq ι] {i : ι} {N j : ℕ}

theorem pos (i : ι) (N : ℕ) (k : ι) : 1 ≤ rod i N k := by
  unfold rod
  split <;> omega

theorem mem (i : ι) (hj : j ≤ N) : rod i j ∈ screen (rod i N) := by
  refine mem_screen.mpr fun k => ⟨pos i j k,?_⟩
  unfold rod
  split <;> omega

theorem row_sum (i : ι) (N : ℕ) (f : (ι → ℤ) → ℕ) :
    ∑ h ∈ screen (rod i N), f h = ∑ j ∈ range (N+1), f (rod i j) := by
  symm
  apply sum_bij (fun j _ => rod i j)
  · exact fun j hj => mem i (Nat.le_of_lt_succ (mem_range.mp hj))
  · intro j _ k _ e
    simpa [rod] using congrFun e i
  · intro h hh
    have hi := mem_screen.mp hh i
    simp [rod] at hi
    let j := (h i-1).toNat
    have hj : (j:ℤ) = h i - 1 := Int.toNat_of_nonneg (by omega)
    refine ⟨j,mem_range.mpr (by omega),?_⟩
    funext k
    by_cases hk : k = i
    · rw [hk,rod,if_pos rfl,hj]; omega
    · have h' := mem_screen.mp hh k
      simp only [rod,if_neg hk] at h' ⊢
      omega
  · exact fun _ _ => rfl

theorem places_eq (i : ι) (hj : j ≤ N) :
    places (rod i N) (rod i j) = N+1-j := by
  have he : rod i N - rod i j + 1 = rod i (N-j) := by
    funext k
    simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply,rod,Nat.cast_sub hj]
    split <;> omega
  rw [places,he,rod_volume]
  omega

theorem spanning_rod (i : ι) (j : ℕ) :
    spanningBlack (rod i j) = 3^(j-1) := by
  let Z := box (rod i j) \ {0,rod i j-1}
  have hz : Z.card = j-1 := by
    dsimp only [Z]
    rw [card_sdiff (ends_subset i j),box_card,rod_volume,ends_card]
    split <;> omega
  have h := sum_pow_mul_eq_add_pow 1 2 Z
  simp only [one_pow,one_mul,hz,show (1:ℕ)+2=3 from rfl] at h
  rw [spanningBlack,rod_volume,rod_sum i j (fun k => 2^(j+1-k))]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro D _
  congr 1
  split <;> omega

theorem figures_count (i : ι) (N : ℕ) :
    (figures (axes ι) (screen (rod i N))).card = 2^N := by
  rw [theorem10_figures,row_sum]
  induction N with
  | zero => simp [H_rod i 0 2 (by decide)]
  | succ N ih =>
    rw [sum_range_succ,ih,H_rod i (N+1) 2 (by decide),pow_succ 2 N]
    simp
    omega

theorem dictionaries_count (i : ι) (N : ℕ) :
    (dictionaries (axes ι) (screen (rod i N))).card = 2^(2^N) := by
  rw [card_dictionaries,figures_count]

theorem patches_count (i : ι) (N : ℕ) :
    (patches (rod i N)).card = 2^(N+2)-2 := by
  rw [theorem10_patches,row_sum]
  simp only [rod_volume]
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ 2 (N+2)]
    have hp : 2 ≤ 2^(N+2) := by
      exact Nat.le_trans (show 2 ≤ 2^1 from le_rfl) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [← Nat.sub_add_comm hp,Nat.mul_two]

theorem full_sum (i : ι) (N : ℕ) :
    (∑ j ∈ range (N+1), H 3 (rod i j)) = 2*3^N := by
  induction N with
  | zero => simp [H_rod i 0 3 (by decide)]
  | succ N ih =>
    rw [sum_range_succ,ih,H_rod i (N+1) 3 (by decide),pow_succ 3 N]
    simp
    omega

theorem full_count (i : ι) (N : ℕ) :
    (fullSearches (screen (rod i N))).card = 2*3^N := by
  rw [theorem10_full,row_sum,full_sum]

theorem figure_search_count (i : ι) (N : ℕ) :
    (figures (axes ι) (screen (rod i N)) ∩ searches (screen (rod i N))).card =
      2^(N-1) := by
  rw [card_figure_searches (pos i N),H_rod i N 2 (by decide)]
  cases N <;> simp


theorem good_double (i : ι) (N : ℕ) :
    2*(good (screen (rod i N))).card = 3^N+1 := by
  rw [theorem10_good,row_sum]
  simp only [spanning_rod]
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,mul_add,ih,Nat.add_sub_cancel,pow_succ]
    ring

theorem good_count (i : ι) (N : ℕ) :
    (good (screen (rod i N))).card = (3^N+1)/2 := by
  rw [← good_double i N,Nat.mul_div_cancel_left _ (by decide)]

theorem search_sum (i : ι) (N : ℕ) :
    (searches (screen (rod i N))).card =
      ∑ j ∈ range (N+1), H 3 (rod i j) * (2^(N+1-j) - 1) := by
  rw [theorem10_searches,row_sum]
  exact sum_congr rfl fun _ hj => by rw [places_eq i (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem search_step (i : ι) (N : ℕ) :
    (searches (screen (rod i (N+1)))).card =
    2*(searches (screen (rod i N))).card + (fullSearches (screen (rod i (N+1)))).card := by
  rw [search_sum,search_sum,theorem10_full,row_sum,sum_range_succ,
    sum_range_succ (fun j => H 3 (rod i j)),mul_sum,← add_assoc,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    have hp : 1 ≤ 2^(N+1-j) := Nat.one_le_pow _ 2 (by decide)
    have e : 2^(N+1+1-j) - 1 = 2*(2^(N+1-j)-1)+1 := by
      rw [show N+1+1-j = (N+1-j)+1 by omega,pow_succ]
      omega
    rw [e]; ring
  · rw [show N+1+1-(N+1)=1 by omega]
    simp

theorem search_double (i : ι) (N : ℕ) :
    (searches (screen (rod i N))).card + 2*2^(N+1) = 2*3^(N+1) := by
  induction N with
  | zero => rw [search_sum]; norm_num [H_rod i 0 3 (by decide)]
  | succ N ih =>
    rw [search_step,full_count,pow_succ 2 (N+1),pow_succ 3 (N+1)]
    linarith

theorem search_count (i : ι) (N : ℕ) :
    (searches (screen (rod i N))).card = 2*(3^(N+1)-2^(N+1)) := by
  rw [Nat.mul_sub_left_distrib,← search_double i N,Nat.add_sub_cancel]

end Grid.Row

