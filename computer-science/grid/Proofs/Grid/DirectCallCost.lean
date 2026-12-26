import Grid.DirectCall

/-! Independent bounds for the witness processor. These count local
questions and witness fields, regardless of how the caller answers the
questions. The cost of evaluating each answer is external. -/
namespace Grid.Physical.Direct
open Scan

theorem callWalk_reads_suffix {m : ℕ} (get : Job m → Bool) (fuel : CallFuel m)
    (w k : ℕ) (v : CallState m) (s : List Bool) (reads : ℕ) :
    let a := callWalk get fuel w k v s reads
    a.reads = reads+k ∧ a.value.2 = s.drop (w*k) := by
  induction k generalizing v s reads with
  | zero => simp [callWalk]
  | succ k ih =>
    simp only [callWalk,ih,List.drop_drop,Nat.mul_succ,show ∀ x : ℕ, x+1+k=x+(k+1) by omega,
      Nat.add_comm w (w*k),and_self]

def callWitnessBits (m : ℕ) : Engine → ℕ
  | .plain | .horn _ => 0
  | .path => callSpan m * (4*m+3)
  | .counterexample => m

theorem callPath_reads_suffix {m : ℕ} (get : Job m → Bool) (s : List Bool) :
    (callPath get s).reads = m+1+(2*(callLimit get).val+3) ∧
    (callPath get s).value.2 = s.drop (callWitnessBits m .path) := by
  let k := 2*(callLimit get).val+3
  have hk : k ≤ 4*m+3 := by
    have H := (callLimit get).isLt
    dsimp only [k]
    omega
  simp only [callPath,callWitnessBits,(callWalk_reads_suffix ..).1,(callWalk_reads_suffix ..).2,
    List.drop_drop,← Nat.mul_add]
  rw [Nat.sub_add_cancel hk]
  exact ⟨True.intro,rfl⟩

theorem localCall_suffix {m : ℕ} (get : Job m → Bool) (b : Engine) (s : List Bool) :
    (localCall get b s).2 = s.drop (callWitnessBits m b) := by
  cases b with
  | plain | horn | counterexample => rfl
  | path => exact (callPath_reads_suffix get s).2

theorem localCall_read_bound {m : ℕ} (get : Job m → Bool) (b : Engine) (s : List Bool) :
    (localCallMeter get b s).reads ≤ Fetch.jobCap m := by
  have hf : (callLimit get).val < 2*m+1 := (callLimit get).isLt
  cases b with
  | plain => exact Nat.zero_le _
  | counterexample =>
    exact (by decide : 1 ≤ 4).trans (Nat.le_add_left _ _)
  | path =>
    simp only [localCallMeter,(callPath_reads_suffix get s).1,Fetch.jobCap]
    have hp : m+1+(2*(callLimit get).val+3) ≤ 5*m+4 := by omega
    exact hp.trans (Nat.le_add_left _ _)
  | horn k =>
    have hi : (callLimit get).val / 2 ≤ m := by omega
    have hp := Nat.mul_le_mul_right m hi
    simp only [localCallMeter,Fetch.jobCap]
    omega

end Grid.Physical.Direct
