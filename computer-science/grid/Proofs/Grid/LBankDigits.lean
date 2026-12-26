import Grid.LBankHalve

/-! Digit count without a unit-cost binary length operation. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

def countStep (b : ℕ) : Script r := halve (b+1) ≫ₛ bumpFixed (reg b)

theorem count_loop (src : Tape) {w : ℕ} (hw : 2 < 2^w) (hb : b+2 < r) (v : File r)
    (hv : Fits v w) (hf : v (reg b) + (v (reg (b+1))).size < 2^w) :
    ∃ u : File r, Fits u w ∧ Same b v u ∧ u (reg b) = v (reg b) + (v (reg (b+1))).size ∧
      Iterations (reg (b+1)) (countStep b) (bank src w v) [] (bank src w u) := by
  generalize he : (v (reg (b+1))).size = n at *
  induction n generalizing v with
  | zero =>
    have hz : v (reg (b+1)) = 0 := by
      by_contra hn
      rw [CircuitRun.size_half (Nat.pos_of_ne_zero hn)] at he
      omega
    exact ⟨v,hv,Same.refl _ _,by simp,
      .stop (bank_AtWord ..) (by rw [digits_value _ _ (hv _),hz])⟩
  | succ n ih =>
    have hp : 0 < v (reg (b+1)) := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h] at he
      simp at he
    rw [CircuitRun.size_half hp] at he
    obtain ⟨z,hz,hs,ho,hE⟩ := halve_spec src v hw hv hb
    have hh := hs b (by omega)
    have hne := reg_ne (show b+1 < r by omega) (show b < r by omega) (by omega)
    let t := Function.update z (reg b) (z (reg b)+1)
    have hfit : z (reg b)+1 < 2^w := by omega
    have ht : Fits t w := updates_fit hz _ _ hfit
    have ht1 : t (reg (b+1)) = v (reg (b+1))/2 := by simp [t,hne,ho]
    have ht0 : t (reg b) = v (reg b)+1 := by simp [t,hh]
    have hn : (t (reg (b+1))).size = n := by rw [ht1]; omega
    obtain ⟨u,hu,hp',ho',H⟩ := ih t ht hn (by omega)
    refine ⟨u,hu,((hs.down (by omega : b ≤ b+1)).trans
      (Same.write z (by omega : b < r) le_rfl _)).trans hp',by omega,?_⟩
    exact .step (bank_AtWord ..) (by rwa [digits_value _ _ (hv _)])
      (hE.seq (inc_changes src w z hz _ hfit)) H

def countDigits (b : ℕ) : Script r :=
  copyLimited (reg b) (reg (b+1)) ≫ₛ erase (reg b) ≫ₛ repeatPositive (reg (b+1)) (countStep b)

theorem count_spec (src : Tape) {w : ℕ} (hw : 2 < 2^w) (hb : b+2 < r) (v : File r)
    (hv : Fits v w) (hf : (v (reg b)).size < 2^w) :
    Writes (countDigits b) src w b v (v (reg b)).size := by
  have hn := reg_ne (show b < r by omega) (show b+1 < r by omega) (by omega)
  let z := Function.update v (reg (b+1)) (v (reg b))
  let t := Function.update z (reg b) 0
  have ht : Fits t w := updates_fit (updates_fit hv _ _ (hv _)) _ _ (Nat.two_pow_pos w)
  have he : t (reg b) + (t (reg (b+1))).size = (v (reg b)).size := by simp [t,z,hn.symm]
  obtain ⟨u,hu,hs,ho,hE⟩ := count_loop src hw hb t ht (he.symm ▸ hf)
  have h1 : Same b v z := Same.write _ (by omega) (by omega) _
  have h2 : Same b z t := Same.write _ (by omega) le_rfl _
  exact ⟨u,hu,(h1.trans h2).trans hs,ho.trans he,
    (copy_changes src w v hn).seq ((erase_changes src w z (reg b)).seq hE.eval)⟩

end Grid.LBank
