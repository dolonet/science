import WritePanel
import BlockBijective

namespace Andreev.Bit

variable {s d : ℕ}

theorem rootSite_injective (d : ℕ) :
    Function.Injective (fun i : Fin (2^d) => rootSite d i.val) := by
  intro i j eq
  have wordEq : blockWord d d 0 i.val = blockWord d d 0 j.val :=
    congrArg (fun p : PackSite d => p.1.val) eq
  exact Fin.ext (blockWord_inj (by simp) (by simp) i.isLt j.isLt wordEq).2

theorem writePanel_top (σ : Setting s d) (i : Fin (2^d)) (a b : Bool) :
    writePanel σ (rootSite d i.val) (.inr (.inr (.inr (a,b)))) = topDigit σ i a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [writePanel, truthBit, decide_eq_true_eq]
  constructor
  · rintro ⟨j, siteEq, digit⟩
    obtain rfl : j = i := rootSite_injective d siteEq
    exact digit
  · intro digit
    exact ⟨i, rfl, digit⟩

theorem writePanel_pad (σ : Setting s d) (big : 2*s < 2^d) :
    ((writePanel σ).program s).pad = (decodeProgram σ).pad := by
  funext i
  have hi : i.val < 2^d := by
    have := i.isLt
    omega
  change writePanel σ (rootSite d i.val) (.inr (.inr (.inr (false,false)))) = _
  rw [writePanel_top σ ⟨i.val, hi⟩ false false]
  rw [topDigit, dif_pos i.isLt, if_pos ⟨rfl,rfl⟩]
  rfl

theorem writePanel_unused (σ : Setting s d) (i : Fin (2^d)) (hi : i.val < s)
    (a b : Bool) (unused : ¬ (a = false ∧ b = false)) :
    writePanel σ (rootSite d i.val) (.inr (.inr (.inr (a,b)))) = false := by
  rw [writePanel_top, topDigit, dif_pos hi, if_neg unused]

theorem writePanel_op (σ : Setting s d) (i : ℕ) (lo : s ≤ i) (hi : i < 2^d) :
    ((writePanel σ).program s).op i = (decodeProgram σ).op i := by
  funext a b
  change writePanel σ (rootSite d i) (.inr (.inr (.inr (a,b)))) = _
  rw [writePanel_top σ ⟨i, hi⟩ a b]
  simp only [topDigit, dif_neg (Nat.not_lt.mpr lo), decodeProgram, dif_pos hi]

end Andreev.Bit

#print axioms Andreev.Bit.rootSite_injective
#print axioms Andreev.Bit.writePanel_top
#print axioms Andreev.Bit.writePanel_pad
#print axioms Andreev.Bit.writePanel_unused
#print axioms Andreev.Bit.writePanel_op
