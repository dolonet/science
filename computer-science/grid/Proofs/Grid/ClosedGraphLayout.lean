import Grid.ClosedGraphCheck
import Grid.ClosedCapacity

/-! Word capacities for all fields used to construct the ordered graph.
The initial all-blank work tape is encoded by a bounded Horner loop. -/
namespace Grid.Closed.Graph
open Register LogGraph

def blankWord (a z : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => blankWord a z k*a+z

theorem blankWord_lt (a z n : ℕ) (h : z < a) : blankWord a z n < a^n := by
  induction n with
  | zero => simp [blankWord]
  | succ n ih =>
    rw [blankWord,pow_succ]
    have he := Nat.mul_le_mul_right a (Nat.succ_le_of_lt ih)
    rw [Nat.succ_mul] at he
    omega

private theorem blankWord_high (a z n : ℕ) : blankWord a z (n+1) = z*a^n+blankWord a z n := by
  induction n with
  | zero => simp [blankWord]
  | succ n ih =>
    calc
      blankWord a z (n+1+1) = (z*a^n+blankWord a z n)*a+z := by rw [blankWord,ih]
      _ = z*a^(n+1)+blankWord a z (n+1) := by
        rw [pow_succ,blankWord]
        ring

theorem blankWord_spec (a : ℕ) (z : Fin a) (n : ℕ) :
    (tapeEquiv a n (fun _ => z)).val = blankWord a z.val n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tapeEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.refl_apply,
      finCongr_apply_mk,Equiv.piFinSucc_apply]
    rw [blankWord_high,← ih]
    change (tapeEquiv a n (fun _ => z)).val+a^n*z.val = _
    rw [Nat.add_comm,Nat.mul_comm]

theorem startLabel_spec (M : LogGraph.Machine q a) (n : ℕ) :
    (startLabel M n).val =
      M.initial.val*((n+2)*(workSize M n*a^workSize M n)) +
      blankWord a M.blank.val (workSize M n)+1 := by
  simp only [startLabel,nodeEquiv,Equiv.coe_fn_mk,configEquiv,start,Equiv.trans_apply,
    Equiv.prodCongr_apply,Equiv.refl_apply,Fin.val_succ,blankWord_spec]
  change (tapeEquiv a (workSize M n) (fun _ => M.blank)).val + a^workSize M n * 0 +
    (workSize M n*a^workSize M n)*0 + ((n+2)*(workSize M n*a^workSize M n))*M.initial.val + 1 = _
  rw [blankWord_spec]
  simp only [Nat.mul_zero,Nat.add_zero]
  rw [Nat.add_comm (blankWord ..),Nat.mul_comm _ M.initial.val]

structure MainBounds (M : LogGraph.Machine q a) (n w : ℕ) : Prop where
  rows : vertexCount M n+3 < 2^w
  workPositive : 0 < workSize M n
  states : q < 2^w
  alphabet : a < 2^w
  width : n+2 < 2^w
  work : workSize M n < 2^w
  tape : a^workSize M n < 2^w
  workTape : workSize M n*a^workSize M n < 2^w
  heads : (n+2)*(workSize M n*a^workSize M n) < 2^w
  factor : M.factor < 2^w

theorem mainBounds (M : LogGraph.Machine q a) (n w : ℕ) (h : vertexCount M n+3 < 2^w) :
    MainBounds M n w := by
  let W := workSize M n
  let P := a^W
  have hw : 0 < W := work_pos M n
  have hq : 0 < q := (Nat.zero_le _).trans_lt M.initial.isLt
  have ha : 0 < a := (Nat.zero_le _).trans_lt M.blank.isLt
  have hp : 0 < P := Nat.pow_pos ha
  have A : W ≤ W*P := Nat.le_mul_of_pos_right W hp
  have B : P ≤ W*P := Nat.le_mul_of_pos_left P hw
  have C : W*P ≤ (n+2)*(W*P) := Nat.le_mul_of_pos_left _ (by omega)
  have D : (n+2)*(W*P) ≤ q*((n+2)*(W*P)) := Nat.le_mul_of_pos_left _ hq
  have Q : q ≤ q*((n+2)*(W*P)) := Nat.le_mul_of_pos_right _ (by positivity)
  have N : n+2 ≤ (n+2)*(W*P) := Nat.le_mul_of_pos_right _ (by positivity)
  have K : q*((n+2)*(W*P)) < 2^w := by change configCount M n < 2^w; unfold vertexCount at h; omega
  have E : a ≤ P := by simpa [P] using Nat.pow_le_pow_right ha (Nat.succ_le_of_lt hw)
  have H : M.factor ≤ W := Nat.le_mul_of_pos_right _ (by unfold logWidth; omega)
  exact ⟨h,hw,Q.trans_lt K,((E.trans B).trans (C.trans D)).trans_lt K,(N.trans D).trans_lt K,
    (A.trans (C.trans D)).trans_lt K,(B.trans (C.trans D)).trans_lt K,(C.trans D).trans_lt K,
    D.trans_lt K,(H.trans (A.trans (C.trans D))).trans_lt K⟩

theorem pairCapacity (M : LogGraph.Machine q a) (n w : ℕ) (h : MainBounds M n w) : PairCapacity M n w :=
  ⟨h.states.le,h.alphabet.le,by have := h.rows; unfold vertexCount at this; omega,h.width,h.work,h.tape⟩

end Grid.Closed.Graph
