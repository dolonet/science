import CostSwitch
import RankedNarrow

namespace Andreev.Cost

open DG285.ProgramCost

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
  {S : Finset K} {s k L t w : ℕ} {T : Table S s}

/-- Record the common input explicitly, as the list product depends on its labels. -/
theorem choice_at_zero (hu : Universal T k) (room : L+t*w+1+L*(t+1) ≤ s) :
    ∃ f : Family T k (Choice L t w), f.commonInput = fun _ => false := by
  let hn : L+t*w ≤ s := le_trans (Nat.le_succ _) ((Nat.le_add_right _ _).trans room)
  have cond : ∀ a : Choice L t w, ∃ u, ∀ x, Accepts T k u x ↔ padded hn (allowed a) x := by
    intro a
    obtain ⟨C,hC⟩ := choice_circuit a
    rw [show allowed a = C.accepted from (funext fun x => propext (hC x)).symm]
    exact hu C room hn
  choose u h using cond
  exact ⟨⟨⟨fun a => padded hn (allowed a), (padded_injective hn).comp allowed_injective⟩,
    u, h, fun _ => false, fun a => ⟨allowed_zero a, fun _ _ => rfl⟩⟩, rfl⟩

/-- Count a large family at the all-zero word under the realization condition alone. -/
theorem large_zero (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {s k : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
      {S : Finset K} {T : Table S s}, N ≤ s → Universal T k →
      ∃ (L t w : ℕ) (f : Family T k (Choice L t w)),
        f.commonInput = (fun _ => false) ∧ 0 < Fintype.card (Choice L t w) ∧
        (1-ε)*(s:ℝ)*Real.logb 2 s ≤ Real.logb 2 (Fintype.card (Choice L t w)) := by
  obtain ⟨N,hn,hN⟩ := choice_budget ε he
  refine ⟨N,hn,?_⟩
  intro s k K _ _ _ S T hs hu
  obtain ⟨L,t,w,hw,room,big,_⟩ := hN s s hs le_rfl
  obtain ⟨f,hf⟩ := choice_at_zero hu room
  refine ⟨L,t,w,f,hf,?_,?_⟩
  · rw [choice_card]
    exact pow_pos hw _
  · rw [choice_card, Nat.cast_pow, Real.logb_pow (by exact_mod_cast hw : 0 < (w:ℝ)),
      Nat.cast_mul]
    exact big

theorem dataVolume_pos {J : Type*} [Fintype J] (f : Family T k J)
    (hj : 0 < Fintype.card J) (hk : k < Fintype.card K) :
    0 < dataVolume T f.commonInput := by
  have h := hj.trans_le (Family.card_le_dataVolume_mul_field_pow f hk)
  exact Nat.pos_of_ne_zero (fun e => by rw [e,zero_mul] at h; exact Nat.lt_irrefl _ h)

#print axioms choice_at_zero
#print axioms large_zero
#print axioms dataVolume_pos

end Andreev.Cost
