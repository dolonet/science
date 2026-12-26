import Grid.ApproxRunMachine

/-! The guarded row needs only two sequential passes over the original
table. The lower half is zero and each input bit occupies one odd
position in the upper half. -/
namespace Grid.GreedyRun
open ApproxRun

def pairs : List Bool → List Bool
  | [] => []
  | b::bs => false::b::pairs bs

def guardBits (bits : List Bool) := List.replicate (2*bits.length) false ++ pairs bits

@[simp] theorem pairs_length (bits : List Bool) : (pairs bits).length = 2*bits.length := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp only [pairs,List.length_cons,ih]; omega

@[simp] theorem guardBits_length (bits : List Bool) : (guardBits bits).length = 4*bits.length := by
  simp only [guardBits,List.length_append,List.length_replicate,pairs_length]
  omega

private theorem pairs_get (bits : List Bool) (i : ℕ) (h : i < 2*bits.length) :
    (pairs bits).get? i = if i%2 = 1 then bits.get? (i/2) else some false := by
  induction bits generalizing i with
  | nil => simp at h
  | cons b bs ih =>
    rcases i with _|(_|i)
    · rfl
    · rfl
    · have hlt : i < 2*bs.length := by simp only [List.length_cons] at h; omega
      simp only [pairs,List.get?_cons_succ,ih i hlt]
      have hm : (i+1+1)%2 = i%2 := by omega
      have hd : (i+1+1)/2 = (i/2)+1 := by omega
      rw [hm,hd,List.get?_cons_succ]

theorem guardBits_exact (T : Truth) : guardBits T.bits = (guardTable T).bits := by
  have hL : 2^(T.arity+1) = 2*T.bits.length := by rw [pow_succ,T.full,Nat.mul_comm]
  apply List.ext_get (by rw [guardBits_length,guard_count])
  intro j hj hk
  let r : Fin (2^(T.arity+2)) := ⟨j,hk.trans_le (guardTable T).full.le⟩
  have hR : j < 4*T.bits.length := hk.trans_le (guard_count T).le
  change (guardBits T.bits).get ⟨j,hj⟩ = (guardTable T).at r
  rw [guard_at]
  change (guardBits T.bits).get ⟨j,hj⟩ = _
  apply Option.some.inj
  rw [← List.get?_eq_get hj]
  simp only [guardRead,r,BudgetVerify.getMeter_eq,Nat.testBit_zero,Nat.testBit_to_div_mod,pow_zero,Nat.div_one,hL]
  by_cases h : j < 2*T.bits.length
  · have hh : j < (List.replicate (2*T.bits.length) false).length := by simpa using h
    rw [guardBits,List.get?_append hh,List.get?_eq_get hh,List.get_replicate]
    rw [Nat.div_eq_of_lt h]
    by_cases hm : j%2 = 1 <;> simp [hm]
  · have hh : (List.replicate (2*T.bits.length) false).length ≤ j := by simpa using Nat.le_of_not_gt h
    let k := j-2*T.bits.length
    have hk' : k < 2*T.bits.length := by dsimp [k]; omega
    have hsum : k + 2*T.bits.length = j := by dsimp [k]; omega
    have hmod : j%2 = k%2 := by rw [← hsum,Nat.add_mul_mod_self_left]
    have hp : (j/2) % 2^T.arity = k/2 := by
      rw [← T.full,← hsum,Nat.add_mul_div_left _ _ (by decide : 0 < 2),Nat.add_mod_right,Nat.mod_eq_of_lt]
      omega
    have hbit : j / (2*T.bits.length) = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [guardBits,List.get?_append_right hh,List.length_replicate,pairs_get _ _ hk',hmod,hbit]
    change (if k%2 = 1 then T.bits.get? (k/2) else some false) =
      some (decide (k%2 = 1) && decide (1%2 = 1) &&
        T.bits.get (Fin.cast T.full.symm (innerRow T.arity r)))
    have he : (Fin.cast T.full.symm (innerRow T.arity r)).val = k/2 := hp
    have hget : T.bits.get? (k/2) = some (T.bits.get (Fin.cast T.full.symm (innerRow T.arity r))) := by
      rw [← he,List.get?_eq_get]
    rw [hget]
    by_cases hm : k%2 = 1 <;> simp [hm]

end Grid.GreedyRun
