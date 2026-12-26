import Grid.ClosedSeek

/-! Read back the fixed-slot Boolean comparisons and closed branch
selection, allowing nested counters to be carried during local scans. -/
namespace Grid.Closed.Register
open Code Macro

theorem flag_lt_two (b : Bool) : b.toNat < 2 := by cases b <;> decide

theorem branch_flag (input : Tape) (w : ℕ) (v : Values r) (hw : 0 < w) (i : Fin r)
    (b : Bool) (hb : v i = b.toNat) (p q : Code r) {out : List Bool} {u : Values r}
    (h : Changes (if b then p else q) input w v out u) :
    Changes (ifPred i p q) input w v out u := by
  cases b
  · exact .no (flag_bit input w v i false hw hb) h
  · exact .yes (flag_bit input w v i true hw hb) h

structure Comparison (r : ℕ) where
  slot : Fin 3 → Fin r
  distinct : Function.Injective slot

namespace Comparison

abbrev flag (d : Comparison r) := d.slot 0
abbrev left (d : Comparison r) := d.slot 1
abbrev right (d : Comparison r) := d.slot 2

def Other (d : Comparison r) (i : Fin r) : Prop := ∀ j, i ≠ d.slot j

theorem ne (d : Comparison r) {i j : Fin 3} (h : i ≠ j) : d.slot i ≠ d.slot j := fun e => h (d.distinct e)

def checkLE (d : Comparison r) (a b : Fin r) : Code r := Macro.le d.flag a b d.left d.right

def checkLT (d : Comparison r) (a b : Fin r) : Code r := Macro.lt d.flag a b d.left d.right

def checkEQ (d : Comparison r) (a b : Fin r) : Code r := Macro.eq d.flag a b d.left d.right

def Result (d : Comparison r) (v u : Values r) (w : ℕ) (b : Bool) : Prop :=
  Fits u w ∧ u d.flag = b.toNat ∧ ∀ j, d.Other j → u j = v j

theorem checkLE_changes (d : Comparison r) (input : Tape) (w : ℕ) (v : Values r)
    (hv : Fits v w) (hw : 0 < w) (hf : v d.flag < 2) {a b : Fin r} (ha : d.Other a) (hb : d.Other b) :
    ∃ u : Values r, d.Result v u w (decide (v a ≤ v b)) ∧ Changes (d.checkLE a b) input w v [] u := by
  obtain ⟨u,hu,hu',hK,hE⟩ := le_changes input w v hv hw hf (ha 1) (hb 1) (hb 2)
    (d.ne (by decide)) (d.ne (by decide)) (d.ne (by decide))
  exact ⟨u,⟨hu,hu',fun j hj => hK j (hj 0) (hj 1) (hj 2)⟩,hE⟩

theorem checkLT_changes (d : Comparison r) (input : Tape) (w : ℕ) (v : Values r)
    (hv : Fits v w) (hw : 0 < w) (hf : v d.flag < 2) {a b : Fin r} (ha : d.Other a) (hb : d.Other b) :
    ∃ u : Values r, d.Result v u w (decide (v a < v b)) ∧ Changes (d.checkLT a b) input w v [] u := by
  obtain ⟨u,⟨hu,hUF,hK⟩,hE⟩ := d.checkLE_changes input w v hv hw hf hb ha
  let bit := decide (v a < v b)
  let t := Function.update u d.flag bit.toNat
  have hFit : bit.toNat < 2^w := by have := below_pow w hw; cases bit <;> simp [Bool.toNat]; omega
  have hF : u d.flag < 2 := hUF.symm ▸ flag_lt_two _
  refine ⟨t,⟨updates_fit hu d.flag _ hFit,by simp [t],?_⟩,hE.seq ?_⟩
  · intro j hj
    have h₀ : j ≠ d.flag := hj 0
    simp [t,h₀,hK j hj]
  · have hh := setPred_changes input w u d.flag bit hw hu hF
    apply branch_flag input w u hw d.flag (decide (v b ≤ v a)) hUF
    by_cases h : v b ≤ v a
    · have h' : ¬ v a < v b := by omega
      simpa [h,h',bit,t] using hh
    · have h' : v a < v b := by omega
      simpa [h,h',bit,t] using hh

theorem checkEQ_changes (d : Comparison r) (input : Tape) (w : ℕ) (v : Values r)
    (hv : Fits v w) (hw : 0 < w) (hf : v d.flag < 2) {a b : Fin r} (ha : d.Other a) (hb : d.Other b) :
    ∃ u : Values r, d.Result v u w (decide (v a = v b)) ∧ Changes (d.checkEQ a b) input w v [] u := by
  obtain ⟨u,⟨hu,hUF,hK⟩,hE⟩ := d.checkLE_changes input w v hv hw hf ha hb
  by_cases hab : v a ≤ v b
  · have hF : u d.flag = true.toNat := by simpa [hab] using hUF
    obtain ⟨t,⟨hT,hTF,hU⟩,hTE⟩ := d.checkLE_changes input w u hu hw (hF.symm ▸ flag_lt_two _) hb ha
    refine ⟨t,⟨hT,?_,fun j hj => (hU j hj).trans (hK j hj)⟩,hE.seq ?_⟩
    · have hh : v b ≤ v a ↔ v a = v b := by omega
      simpa [hK a ha,hK b hb,hh] using hTF
    · exact branch_flag input w u hw d.flag true hF _ _ hTE
  · have hF : u d.flag = false.toNat := by simpa [hab] using hUF
    have h' : ¬ v a = v b := by omega
    refine ⟨u,⟨hu,by simpa [h'] using hF,hK⟩,hE.seq ?_⟩
    exact branch_flag input w u hw d.flag false hF _ _ (.skip _)

end Comparison
end Grid.Closed.Register
