import Consequences

/-! A sufficient subsequence of the fixed-prime powers. Keeping the
entire quadratic plane still suffices for every fixed positive exponent. -/
namespace DG29.Wide
open DG285 DG285.Plane
variable (p : ℕ) [hp : Fact p.Prime] (k : ℕ → ℕ) (N r : ℕ)

def Margin : Prop :=
  ∀ m : ℕ, m ≠ 0 → let q := p^(m*(2*r))
    N ≤ q → (p^m)^2 ≤ min (k q + 1) (q - k q)

def PowerMargin (θ : ℝ) : Prop :=
  ∀ h : ℕ, N ≤ p^h → ((p^h : ℕ) : ℝ)^θ ≤
    ((min (k (p^h) + 1) (p^h - k (p^h)) : ℕ) : ℝ)

theorem integer_margin {θ : ℝ} (pos : 0 < θ) (h : PowerMargin p k N θ) :
    ∃ r, 2 ≤ r ∧ Margin p k N r := by
  obtain ⟨t,ht⟩ := exists_nat_ge (1/θ)
  let r := t+2
  have hr : 2 ≤ r := by omega
  have hrθ : 1 ≤ θ * r := by
    rw [mul_comm,← div_le_iff pos]
    exact ht.trans (by exact_mod_cast (show t ≤ r by omega))
  refine ⟨r, hr, ?_⟩
  intro m _
  let q := p^(m*(2*r))
  change N ≤ q → (p^m)^2 ≤ min (k q + 1) (q - k q)
  intro hN
  let d := min (k q + 1) (q - k q)
  have he : q = ((p^m)^2)^r := by dsimp [q]; rw [pow_mul,pow_mul]
  have hq : 1 ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_pow (m*(2*r)) p hp.out.pos
  have hq' : (q : ℝ) ≤ (d : ℝ)^r := by
    calc
      _ = (q : ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (q : ℝ)^(θ*r) := Real.rpow_le_rpow_of_exponent_le hq hrθ
      _ = ((q : ℝ)^θ)^r := Real.rpow_mul_natCast (by positivity) θ r
      _ ≤ _ := pow_le_pow_left (by positivity) (h _ hN) _
  have hn : q ≤ d^r := by exact_mod_cast hq'
  rw [he] at hn
  exact (Nat.pow_le_pow_iff_left (by omega : r ≠ 0)).mp hn

theorem choose_base (s : ℕ) :
    ∃ m : ℕ, m ≠ 0 ∧ N+8*s+3 ≤ p^m ∧ p^m ≤ p*(N+8*s+3) := by
  let b := N+8*s+3
  let m := Nat.clog p b
  have hm : 0 < m := Nat.clog_pos hp.out.one_lt (by omega)
  refine ⟨m,hm.ne',Nat.le_pow_clog hp.out.one_lt _,?_⟩
  have hlt : p^(m-1) < b := Nat.pow_pred_clog_lt_self hp.out.one_lt (by omega)
  calc
    _ = p*p^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel hm]
    _ ≤ _ := Nat.mul_le_mul_left _ hlt.le

theorem size_room {K : Type} [Fintype K] {s m : ℕ} (hm : m ≠ 0) (hr : 2 ≤ r)
    (low : N+8*s+3 ≤ p^m) (card : Fintype.card K = p^(m*(2*r))) (h : Margin p k N r) :
    Room (GaloisField p m) K s (k (Fintype.card K)) := by
  let q := p^(m*(2*r))
  have hN : N ≤ q := by
    have := Nat.le_self_pow (by omega : 2*r ≠ 0) (p^m)
    dsimp [q]; rw [pow_mul]; omega
  obtain ⟨hl,hu⟩ := le_min_iff.mp (h m hm hN)
  unfold Room D
  rw [GaloisField.card p m hm,card]
  have lt : p^m*(s-1) < (p^m)^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  rw [sq] at hu
  have hp0 : 0 < p^m*p^m := Nat.mul_pos (by omega) (by omega)
  refine ⟨by omega,by omega, (Nat.sub_le _ _).trans ?_⟩
  apply Nat.le_sub_of_add_le
  rw [Nat.add_comm]
  exact Nat.add_le_of_le_sub (by omega) hu

#print axioms integer_margin
#print axioms choose_base
#print axioms size_room
end DG29.Wide
