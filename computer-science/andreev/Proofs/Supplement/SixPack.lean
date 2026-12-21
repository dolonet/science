import SixBlockTrace
import PackedEnd

namespace Andreev.SixCheck

/-- Each block holds the twenty coefficient columns at a single power.
The remaining right sides are carried as a suffix. -/
def sixPack (w : ℕ) (v : PairPlane) (rhs : ℕ) : ℕ → PairPlane → ℕ
  | 0, _ => rhs
  | m+1, u => PairPlane.traceBlock w u + (sixPack w v rhs m (u.mul v) <<< (w*20))

theorem packed_cut {w n r : ℕ} (hr : r < 2^(w*n)) (s : ℕ) :
    (r + (s <<< (w*n))) >>> (w*n) = s := by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mul_comm s,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hr,zero_add]

theorem packed_prefix {w n j : ℕ} (r s : ℕ) (hj : j < n) :
    packedRow w (r + (s <<< (w*n))) j = packedRow w r j := by
  rw [packedRow_eq,packedRow_eq,Nat.shiftLeft_eq,Nat.pow_mul]
  rw [show (2^w)^n = (2^w)^j * (2^w * (2^w)^(n-j-1)) by
    rw [← Nat.pow_succ',← Nat.pow_add]; congr 1; omega]
  rw [show s * ((2^w)^j * (2^w * (2^w)^(n-j-1))) =
    (2^w)^j * (2^w * (s * (2^w)^(n-j-1))) by ring,
    Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_left]

theorem sixPack_tail (w : ℕ) (v : PairPlane) (rhs m : ℕ) (u : PairPlane) :
    sixPack w v rhs m u >>> (w*(m*20)) = rhs := by
  induction m generalizing u with
  | zero => simp [sixPack]
  | succ m ih =>
    rw [sixPack,show w*((m+1)*20) = w*20 + w*(m*20) by ring,
      Nat.shiftRight_add, packed_cut (PairPlane.traceBlock_lt w u), ih]

variable {K : Type*} [Field K] [CharP K 2]

theorem sixPack_bit (a b : K) (ha : a^10 = a^3+1) (hb : b^2 + b = a^7)
    {w : ℕ} (v : PairPlane) (rhs m : ℕ) (u : PairPlane) {i j : ℕ} (hi : i < w)
    (hj : j < m*20) :
    liftBit (wt (packedRow w (sixPack w v rhs m u) j) i) =
      absTr (kval a b (u.read i) *
        (kval a b (v.read i)^(j/20) * basisBit a b (j%20))) := by
  induction m generalizing u j with
  | zero => omega
  | succ m ih =>
    rw [sixPack]
    by_cases small : j < 20
    · rw [packed_prefix _ _ small, PairPlane.traceBlock_bit a b ha hb u hi small,
        Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,pow_zero,one_mul]
    · obtain ⟨l,rfl⟩ : ∃ l, j = 20+l := ⟨j-20,by omega⟩
      rw [packed_tail w 20,packed_cut (PairPlane.traceBlock_lt w u),
        ih (u.mul v) (by omega), PairPlane.val_mul a b ha hb,
        show (20+l)/20 = l/20+1 by omega, show (20+l)%20 = l%20 by omega, pow_succ']
      congr 1
      ring

#print axioms packed_cut
#print axioms packed_prefix
#print axioms sixPack_tail
#print axioms sixPack_bit

end Andreev.SixCheck
