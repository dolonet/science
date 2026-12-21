import FieldTower
import RealBound

namespace DG29
open DG285 DG285.Plane

theorem le_two_pow_self (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have : 0 < (2:ℕ)^n := pow_pos (by decide) _
    omega

/-- Absorb the jump to a power of p. The size a may include a constant threshold. -/
theorem fixed_size {p s a : ℕ} (hp : p.Prime) (hs : 2 ≤ s)
    (ha : (p+1)*s ≤ a) :
    ∃ m b : ℕ, m ≠ 0 ∧ a ≤ p^m ∧ 8*(s-1) < p^m ∧ p^m ≤ 2^b ∧
      16*b*(s-1)^2 < (p^m)^2 ∧
      (p^m)^4 ≤ p^4 * 1048576 * a^4 * (Nat.clog 2 a + 1)^2 := by
  have ha' : s ≤ a := by rw [Nat.add_mul, one_mul] at ha; exact (Nat.le_add_left _ _).trans ha
  have ha2 := hs.trans ha'
  obtain ⟨j,hj,hmargin,hupper⟩ :=
    binary_size ha2 (Nat.le_pow_clog (by decide : 1 < 2) a)
  have ja : a ≤ 2^j := by omega
  have jp : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, pow_zero] at ja
    omega
  let m := Nat.clog p (2^j)
  have hpow : 2^j ≤ p^m := Nat.le_pow_clog hp.one_lt _
  have hm : 0 < m := Nat.clog_pos hp.one_lt (ha2.trans ja)
  have hP : p^m ≤ p * 2^j := by
    have hlt : p^(m-1) < 2^j := Nat.pow_pred_clog_lt_self hp.one_lt (ha2.trans ja)
    calc
      _ = p * p^(m-1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
      _ ≤ _ := Nat.mul_le_mul_left _ hlt.le
  refine ⟨m,j+p,hm.ne',ja.trans hpow,by omega,?_,?_,?_⟩
  · rw [pow_add, Nat.mul_comm (2^j)]
    exact hP.trans (Nat.mul_le_mul_right _ (le_two_pow_self p))
  · have hb : j+p ≤ j*(p+1)^2 := by
      have h := Nat.mul_le_mul_right p jp
      have h1 : j+p ≤ j*(p+1) := by rw [Nat.mul_add, mul_one]; omega
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _))
    have hsmall : (p+1)*(s-1) ≤ a-1 := by
      have h : (p+1)*(s-1)+(p+1) = (p+1)*s := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s)]
      omega
    calc
      _ ≤ 16*(j*(p+1)^2)*(s-1)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
      _ = 16*j*((p+1)*(s-1))^2 := by ring
      _ ≤ 16*j*(a-1)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall _)
      _ < (2^j)^2 := hmargin
      _ ≤ _ := Nat.pow_le_pow_left hpow _
  · calc
      _ ≤ (p*2^j)^4 := Nat.pow_le_pow_left hP _
      _ = p^4*(2^j)^4 := by rw [mul_pow]
      _ ≤ p^4*(1048576*a^4*(Nat.clog 2 a + 1)^2) := Nat.mul_le_mul_left _ hupper
      _ = _ := by ring

/-- Range needed by both corollaries, retaining the whole plane. -/
theorem room_through_third {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    {s k : ℕ} (params : Parameters F K s)
    (low : johnson (Fintype.card K) ≤ k) (high : 3*k ≤ Fintype.card K) :
    Room F K s k := by
  have h := params.room
  refine ⟨h.1,h.2.1.trans low,?_⟩
  have hF : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have sq : 2 * (Fintype.card F * Fintype.card F) ≤ Fintype.card K := by
    rw [params.extension, ← pow_two]
    have h : 2 ≤ (Fintype.card F)^2 :=
      hF.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    exact (Nat.mul_le_mul_right ((Fintype.card F)^2) h).trans (by ring_nf; exact le_rfl)
  omega

#print axioms fixed_size
#print axioms room_through_third
end DG29
