import OneCopyRead

namespace Andreev.Bit

open Andreev.Network Andreev.Projection Turing

theorem decoder_time_bound {q k n : ℕ} (hk : k < q) (hn : n ≤ q) :
    decoderTime q k n ≤ 96 * (q+1)^7 := by
  let L := n * (12 * (q+1)^4)
  have hl : L ≤ 12 * (q+1)^5 := by
    refine (Nat.mul_le_mul_right _ (show n ≤ q+1 by omega)).trans ?_
    rw [show (q+1)^5 = (q+1)^4 * (q+1) by ring]
    exact le_of_eq (by ac_rfl)
  have h₅ : 1 ≤ (q+1)^5 := Nat.one_le_pow _ _ (by omega)
  have h₂ : (k+1)*q+1 ≤ 2*(q+1)^2 := by
    have := Nat.mul_le_mul_right q (show k+1 ≤ q by omega)
    nlinarith
  have ha : L + 1 ≤ 13 * (q+1)^5 := by omega
  have hb : (L+1)*((k+1)*q+1) ≤ 26*(q+1)^7 :=
    (Nat.mul_le_mul ha h₂).trans (le_of_eq (by ring))
  have hc : (q+1)^5 ≤ (q+1)^7 := Nat.pow_le_pow_right (by omega) (by decide)
  change 2 * ((L + 1) * ((k+1)*q + 1)) + 1 + L + 1 + (L + 1) ≤ _
  omega

/-- At the prescribed field bound, a single machine decodes from one
coefficient tape and a fixed polynomial-length auxiliary string. -/
theorem prescribed_read {s n m k : ℕ} (hs : 2 ≤ s) (c : RawCircuit n m) (hm : m ≤ s)
    (K : Type) [Field K] [Fintype K] (e : Fin (Fintype.card K) ≃ K)
    (h : (48504000000 : ℝ) * s * Real.logb 2 (Fintype.card K) ≤
      min (k : ℝ) (Real.sqrt (Fintype.card K))) (hu : k ≤ Fintype.card K / 3) :
    let q := Fintype.card K
    ∃ (w : ReadableTable K k c.accepted) (qs : List Request),
      (qs.bind requestCode).length ≤ 96 * (q+1)^7 ∧
      ∀ f : {f : BoundedPolynomial K k // ∀ x, w.matrix x (f.val.eval x) = true},
        Nonempty (TM2OutputsInTime decoder (inputStream (bitTape e f.val) qs)
          (some ((List.finRange n).map (w.equiv f).val)) (96 * (q+1)^7)) := by
  intro q
  obtain ⟨w⟩ := prescribed_field hs c hm K h hu
  have hn : n ≤ q := by simpa [q] using Fintype.card_le_of_embedding w.address
  have hk : k < q := by have : 1 < q := Fintype.one_lt_card; dsimp [q] at *; omega
  obtain ⟨qs,_,hsz,run⟩ := one_copy_read e w hk
  have time := decoder_time_bound hk hn
  refine ⟨w,qs,?_,fun f => ?_⟩
  · have := Nat.mul_le_mul_right ((k+1)*q+1)
      (show n * (12 * (q+1)^4) ≤ n * (12 * (q+1)^4) + 1 by omega)
    unfold decoderTime at time
    dsimp only at time
    refine hsz.trans (this.trans (le_trans ?_ time))
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_trans _ (Nat.le_add_right _ _)
    exact Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
  · obtain ⟨r⟩ := (run f).2
    exact ⟨⟨r.toEvalsTo,r.steps_le_m.trans time⟩⟩

#print axioms decoder_time_bound
#print axioms prescribed_read

end Andreev.Bit
