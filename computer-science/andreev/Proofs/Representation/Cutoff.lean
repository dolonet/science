import Field27
import Reduction
import Mathlib.Data.Nat.Choose.Dvd

/-! The integer cutoff and the fourth-power specialization of the grid.
The bound uses an integer upper bound for the binary logarithm. -/
namespace DG285.Plane

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]

theorem frobenius_add {p m : ℕ} (hp : p.Prime) (hz : (p : K) = 0)
    (x y : K) : (x+y)^(p^m) = x^(p^m) + y^(p^m) := by
  have step (u v : K) : (u+v)^p = u^p + v^p := by
    rw [add_pow, Finset.sum_range_succ, Finset.sum_eq_single 0]
    · simp [add_comm]
    · intro i hi hne
      obtain ⟨b,hb⟩ := hp.dvd_choose_self hne (Finset.mem_range.mp hi)
      rw [hb, Nat.cast_mul, hz, zero_mul, mul_zero]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr hp.pos))
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, ih, step, pow_mul, pow_mul]

instance capDecidable (q : ℕ) : DecidablePred (strictCap q) :=
  fun d => inferInstanceAs (Decidable (q ^ (4*d^2) < 2 ^ q))

def johnson (q : ℕ) := Nat.findGreatest (strictCap q) q

theorem small {q d : ℕ} (hq : 2 ≤ q) (h : strictCap q d) : 4*d^2 < q := by
  by_contra hn
  exact Nat.not_lt_of_ge ((Nat.pow_le_pow_left hq q).trans
    (Nat.pow_le_pow_right (by omega) (le_of_not_gt hn))) h

theorem maximal {q : ℕ} (hq : 2 ≤ q) :
    strictCap q (johnson q) ∧ ∀ d, strictCap q d → d ≤ johnson q := by
  constructor
  · have h : strictCap q 0 := by
      simp only [strictCap, zero_pow (by decide : 2 ≠ 0), mul_zero, pow_zero]
      exact lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_self_pow (by omega : q ≠ 0) 2)
    exact Nat.findGreatest_spec (Nat.zero_le q) h
  · intro d hd
    have := small hq hd
    have := Nat.le_self_pow (by decide : 2 ≠ 0) d
    exact Nat.le_findGreatest (by omega : d ≤ q) hd

/-- b is any integer upper bound for log₂(P), e.g. b=m for P=2^m. -/
theorem degree_fits {P b s : ℕ} (hP : 0 < P) (hlog : P ≤ 2^b)
    (margin : 16*b*(s-1)^2 < P^2) :
    strictCap (P^4) (P*(s-1)) := by
  let d := 4 * (P*(s-1))^2
  have h : b*(4*d) < P^4 := by
    calc
      b*(4*d) = P^2 * (16*b*(s-1)^2) := by dsimp [d]; ring
      _ < P^2 * P^2 := Nat.mul_lt_mul_of_pos_left margin (pow_pos hP 2)
      _ = P^4 := by ring
  change (P^4)^d < 2^(P^4)
  rw [← Nat.pow_mul]
  exact (Nat.pow_le_pow_left hlog (4*d)).trans_lt (by
    rw [← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide) h)

theorem room_at_cutoff {s : ℕ} (hc : Fintype.card K = Fintype.card F ^ 4)
    (big : 8*(s-1) < Fintype.card F)
    (fit : strictCap (Fintype.card K) (D F s)) :
    Room F K s (johnson (Fintype.card K)) := by
  have hp : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hmax := maximal hq
  refine ⟨big, hmax.2 _ fit, ?_⟩
  have h1 := small hq hmax.1
  have h2 := Nat.le_self_pow (by decide : 2 ≠ 0) (johnson (Fintype.card K))
  have h3 : 2 * (Fintype.card F * Fintype.card F) ≤ Fintype.card K := by
    rw [hc]
    have h4 := Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card F)
    calc
      _ ≤ Fintype.card F ^ 2 * (Fintype.card F * Fintype.card F) :=
        Nat.mul_le_mul_right _ (hp.trans h4)
      _ = _ := by ring
  omega

#print axioms frobenius_add
#print axioms maximal
#print axioms degree_fits
#print axioms room_at_cutoff
end DG285.Plane
