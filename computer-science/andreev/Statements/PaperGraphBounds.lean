import PaperGraphInput
import ColorGeneral
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Andreev.Bit.PaperGraph

namespace Request

/-- The extra integral logarithm unit costs at most a factor of two. -/
theorem L_le_two_log (i : Request) : (i.L : ℝ) ≤ 2 * Real.logb 2 i.q := by
  have two : (1 : ℝ) < 2 := by norm_num
  have hq : (2 : ℝ) ≤ i.q := by exact_mod_cast i.order_ge_two
  have hqPos : (0 : ℝ) < i.q := (by norm_num : (0 : ℝ) < 2).trans_le hq
  have hone : 1 ≤ Real.logb 2 i.q := by
    rw [← Real.logb_self_eq_one two]
    exact Real.logb_le_logb_of_le two (by norm_num) hq
  have hlog : (Nat.log 2 i.q : ℝ) ≤ Real.logb 2 i.q := by
    rw [Real.le_logb_iff_rpow_le two hqPos, Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt ((by decide : 0 < 2).trans_le i.order_ge_two))
  simp only [L, Nat.cast_add, Nat.cast_one]
  linarith

theorem integral_budget (i : Request) (C : ℕ) :
    ((C * (i.N + 1) * i.L : ℕ) : ℝ) ≤ (4 * (C : ℝ)) * i.N * Real.logb 2 i.q := by
  have hN := i.size_pos
  have size : (i.N : ℝ) + 1 ≤ 2 * i.N := by
    exact_mod_cast (show i.N + 1 ≤ 2 * i.N by omega)
  calc
    ((C * (i.N + 1) * i.L : ℕ) : ℝ) ≤ (C : ℝ) * (2 * i.N) * (2 * Real.logb 2 i.q) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul (mul_le_mul_of_nonneg_left size (by positivity)) i.L_le_two_log
        (by positivity) (by positivity)
    _ = _ := by ring

/-- A sufficient absolute constant for the routing hypothesis in Lemma 5. -/
def RoutingRoom (i : Request) : Prop :=
  (4000000 : ℝ) * i.N * Real.logb 2 i.q ≤ Real.sqrt i.q

theorem routing_budget (i : Request) (h : i.RoutingRoom) :
    (1000000 * (i.N + 1) * i.L)^2 ≤ i.q := by
  have hb : ((1000000 * (i.N + 1) * i.L : ℕ) : ℝ) ≤ Real.sqrt i.q := by
    have hInt := i.integral_budget 1000000
    rw [show (4 * (1000000 : ℕ) : ℝ) = 4000000 by norm_num] at hInt
    exact hInt.trans h
  exact_mod_cast (Real.le_sqrt (by positivity) (by positivity)).mp hb

theorem routing_size_le_order (i : Request) (h : i.RoutingRoom) : i.N ≤ i.q := by
  let b := 1000000 * (i.N + 1) * i.L
  have hs : i.N + 1 ≤ 1000000 * (i.N + 1) := by omega
  have hb : i.N ≤ b := (Nat.le_succ _).trans (hs.trans
    (Nat.le_mul_of_pos_right _ i.L_pos))
  exact hb.trans ((Nat.le_mul_self b).trans (by simpa only [pow_two] using i.routing_budget h))

/-- The comparison bounds in Lemmas 2 and 9 with a sufficient absolute constant. -/
def ComparisonRoom (i : Request) : Prop :=
  (96000000 : ℝ) * i.N * Real.logb 2 i.q ≤ min (i.k : ℝ) (Real.sqrt i.q) ∧
  (i.k : ℝ) ≤ (i.q : ℝ) / 3

theorem comparison_budget (i : Request) (h : i.ComparisonRoom) :
    let b := routeScale i.n i.m i.L
    b^2 ≤ i.q ∧ 4 * b ≤ i.k ∧ i.k ≤ i.q / 3 := by
  intro b
  have hb : ((4 * b : ℕ) : ℝ) ≤ min (i.k : ℝ) (Real.sqrt i.q) := by
    have eq : 4 * b = 24000000 * (i.N + 1) * i.L := by
      simp only [b, routeScale, N, ← Nat.mul_assoc]
    rw [eq]
    have hInt := i.integral_budget 24000000
    rw [show (4 * (24000000 : ℕ) : ℝ) = 96000000 by norm_num] at hInt
    exact hInt.trans h.1
  have hs : (b : ℝ) ≤ Real.sqrt i.q := by
    have hb' : (b : ℝ) ≤ ((4 * b : ℕ) : ℝ) := by
      exact_mod_cast (show b ≤ 4 * b by omega)
    exact hb'.trans (le_min_iff.mp hb).2
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (Real.le_sqrt (by positivity) (by positivity)).mp hs
  · exact_mod_cast (le_min_iff.mp hb).1
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).2
    exact_mod_cast (le_div_iff (by norm_num : (0 : ℝ) < 3)).mp h.2

theorem comparison_cap_lt (i : Request) (h : i.ComparisonRoom) : i.k < i.q := by
  have hq : 0 < i.q := by have := i.order_ge_two; omega
  exact lt_of_le_of_lt (i.comparison_budget h).2.2 (Nat.div_lt_self hq (by decide))

/-- The three bounds in Lemma 12, where the logarithm is binary. -/
def LinearRoom (i : Request) : Prop :=
  2 ≤ i.f.natDegree ∧
  (96000000 : ℝ) * i.N * Real.logb 2 i.q ≤
    min ((i.k : ℝ) / i.p)
      (min ((i.p ^ ((i.f.natDegree - 1) / 2) : ℕ) : ℝ)
        (((i.q : ℝ) - i.k) / ((i.f.natDegree : ℝ) * i.p)))

theorem linear_budget (i : Request) (h : i.LinearRoom) :
    let b := routeScale i.n i.m i.L
    2 ≤ i.f.natDegree ∧ i.p * (4 * b) ≤ i.k ∧
    4 * b ≤ i.p ^ ((i.f.natDegree - 1) / 2) ∧
    i.f.natDegree * i.p * (4 * b) + i.k ≤ i.q := by
  intro b
  have hp : (0 : ℝ) < i.p := by exact_mod_cast i.hp.out.pos
  have hh : (0 : ℝ) < i.f.natDegree := by exact_mod_cast i.irr.out.natDegree_pos
  have eq : 4 * b = 24000000 * (i.N + 1) * i.L := by
    simp only [b, routeScale, N, ← Nat.mul_assoc]
  have hInt := i.integral_budget 24000000
  rw [show (4 * (24000000 : ℕ) : ℝ) = 96000000 by norm_num] at hInt
  have hb := hInt.trans h.2
  rw [← eq] at hb
  obtain ⟨hk, hmin⟩ := le_min_iff.mp hb
  obtain ⟨hd, hr⟩ := le_min_iff.mp hmin
  refine ⟨h.1, ?_, ?_, ?_⟩
  · have hk' := (le_div_iff hp).mp hk
    rw [mul_comm] at hk'
    exact_mod_cast hk'
  · exact_mod_cast hd
  · have hr' := (le_div_iff (mul_pos hh hp)).mp hr
    rw [mul_comm] at hr'
    exact_mod_cast (show (i.f.natDegree : ℝ) * i.p * ((4 * b : ℕ) : ℝ) + i.k ≤ i.q by
      linarith only [hr'])

theorem linear_cap_lt (i : Request) (h : i.LinearRoom) : i.k < i.q := by
  have hb : 0 < routeScale i.n i.m i.L :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) i.L_pos
  have hh := i.irr.out.natDegree_pos
  have hp := i.hp.out.pos
  have hc : 0 < i.f.natDegree * i.p * (4 * routeScale i.n i.m i.L) :=
    Nat.mul_pos (Nat.mul_pos hh hp) (Nat.mul_pos (by decide) hb)
  have budget := (i.linear_budget h).2.2.2
  omega

theorem word_length_order_size (i : Request) (hk : i.k ≤ i.q) :
    i.word.length ≤ 16 * (i.q + i.N)^2 := by
  have hq := i.order_ge_two
  have H := Nat.le_mul_self (i.q + i.N)
  have hN : i.N ≤ i.q + i.N := Nat.le_add_left _ _
  have hQ : i.q ≤ i.q + i.N := Nat.le_add_right _ _
  have Nsq := Nat.mul_le_mul hN hN
  have Qsq := Nat.mul_le_mul hQ hQ
  have len := i.word_length
  rw [pow_two, pow_two] at len
  rw [pow_two]
  omega

theorem routing_word_length (i : Request) (h : i.RoutingRoom) (hk : i.k = 0) :
    i.word.length ≤ 15 * i.q ^ 2 := by
  have bound := i.routing_size_le_order h
  have sq := Nat.mul_le_mul bound bound
  have one : 1 ≤ i.q * i.q := by
    have := i.order_ge_two
    have := Nat.le_mul_self i.q
    omega
  have hq := Nat.le_mul_self i.q
  have len := i.word_length
  rw [pow_two, pow_two] at len
  rw [pow_two]
  omega

end Request

#print axioms Request.routing_budget
#print axioms Request.comparison_budget
#print axioms Request.comparison_cap_lt
#print axioms Request.linear_budget
#print axioms Request.linear_cap_lt
#print axioms Request.word_length_order_size
#print axioms Request.routing_word_length

end Andreev.Bit.PaperGraph
