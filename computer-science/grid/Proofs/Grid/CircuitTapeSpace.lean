import Grid.CircuitTapeEmit
import Grid.CircuitTapeAddress

/-! Working storage is measured in fixed-width binary register words.
The input tape and output tape are external. The simulated machine,
the clock coefficient and degree, and both finite symbol tables are fixed. -/
namespace Grid.TimeCircuit
open Grid.Complexity.CookTableau Grid.Complexity.Guard Grid.Complexity.Stream

def scaleConstant (S c d : ℕ) :=
  (c+1)*(2*c+1)*(S*slots S+S+7)+c+d+2

def controlBound (S c d n : ℕ) :=
  scaleConstant S c d * (n+1)^(2*d+2)

def wordWidth (S c d n : ℕ) := (controlBound S c d n).size + 6

theorem size_pow_upper (a e : ℕ) : (a^e).size ≤ e * a.size + 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (Grid.ScanDigits.size_product _ _).trans (by omega)

theorem wordWidth_logarithmic (S c d n : ℕ) :
    wordWidth S c d n ≤ (2*d+2)*(n+1).size + (scaleConstant S c d).size + 7 := by
  unfold wordWidth controlBound
  have ha := Grid.ScanDigits.size_product (scaleConstant S c d) ((n+1)^(2*d+2))
  have hb := size_pow_upper (n+1) (2*d+2)
  omega

theorem control_gate_bound (S c d n : ℕ) :
    gateCount S (band n (clock c d n)) (clock c d n)+4 ≤ controlBound S c d n := by
  apply (polynomial_gate_count S c d n).trans
  unfold controlBound scaleConstant
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

theorem clock_registers (S c d n : ℕ) (hS : 0 < S) (j : ℕ) (hj : j ≤ d) :
    let U := controlBound S c d n
    ∀ x ∈ [n, n+1, c, d, j, (n+1)^j, clock c d n, (clock c d n)+1,
      band n (clock c d n)], x ≤ U := by
  let K := scaleConstant S c d
  let U := controlBound S c d n
  let T := clock c d n
  let A := (n+1)^(2*d+2)
  have hk : 1 ≤ K := (by decide : 1 ≤ 2).trans (Nat.le_add_left ..)
  have hc : c ≤ K :=
    (Nat.le_add_left c ((c+1)*(2*c+1)*(S*slots S+S+7))).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hd : d ≤ K := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hA : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have hK : K ≤ U := Nat.le_mul_of_pos_right _ hA
  have hU : A ≤ U := Nat.le_mul_of_pos_left _ hk
  have hn : n+1 ≤ A := by
    simpa [A] using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ 2*d+2 by omega)
  have hp : (n+1)^j ≤ A :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have hm := control_gate_bound S c d n
  have hB : band n T ≤ U := by
    have hpos : 0 < S * slots S := Nat.mul_pos hS (by unfold slots; omega)
    have hbody : bodySize S (band n T) T ≤ gateCount S (band n T) T + 4 := by
      exact (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    exact (Nat.le_mul_of_pos_right (band n T) hpos).trans
      ((Nat.le_mul_of_pos_left (band n T * (S*slots S)) (Nat.succ_pos T)).trans
        (hbody.trans hm))
  have hT : T+1 ≤ band n T := by unfold band; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Nat.le_succ _).trans (hn.trans hU)
  · exact hn.trans hU
  · exact hc.trans hK
  · exact hd.trans hK
  · exact hj.trans (hd.trans hK)
  · exact hp.trans hU
  · exact (Nat.le_succ T).trans (hT.trans hB)
  · exact hT.trans hB
  · exact hB

theorem layout_register_bits {q a r : ℕ} (M : Machine q a r) (c d n : ℕ) :
    let S := alphabetSize q a
    let T := clock c d n
    let B := band n T
    let m := gateCount S B T
    let w := wordWidth S c d n
    signedWidth m ≤ w ∧
    (∀ x ∈ [S, B, T, T+1, B*S, B*S+1, slots S, S*slots S,
      B*(S*slots S), bodySize S B T, m, m+2, m+3, m+4], x.size ≤ w) ∧
    ∀ i : Fin m, (addressRegisters (splitAddress i)).length ≤ 4 ∧
      ∀ x ∈ addressRegisters (splitAddress i), x.size ≤ w := by
  dsimp only
  let S := alphabetSize q a
  let T := clock c d n
  let B := band n T
  let m := gateCount S B T
  let U := controlBound S c d n
  have hS : 0 < S := by
    simp only [S, alphabetSize]
    exact Nat.mul_pos (Nat.zero_lt_of_lt M.blank.isLt) (Nat.succ_pos _)
  have hB : 0 < B := by simp only [B, band]; omega
  have hm : m+4 ≤ U := control_gate_bound S c d n
  have hw : (m+4).size ≤ U.size := Nat.size_le_size hm
  refine ⟨Nat.add_le_add_right hw _, ?_, ?_⟩
  · intro x hx
    exact (Nat.size_le_size ((layout_words (T := T) hS hB x hx).trans hm)).trans
      (Nat.le_add_right ..)
  · intro i
    obtain ⟨h, hx⟩ := finite_split_words hS hB i
    exact ⟨h, fun x hi => (hx x hi).trans ((Nat.size_le_size (by omega : m ≤ m+4)).trans
      (hw.trans (Nat.le_add_right ..)))⟩

end Grid.TimeCircuit
