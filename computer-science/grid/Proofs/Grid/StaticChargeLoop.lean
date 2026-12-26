import Grid.StaticChargeStep

/-! A tail-recursive controller with an additive movement counter.
A bound applies to each prefix, including the last active step. -/
namespace Grid.Physical.Static.Charge
open Scan Direct Run
open Dispatch (Mark Stack Meter Machine)
variable {a b c e g h m t B d : ℕ}
variable (A : Input B d m t)
variable (bits : List Bool) (o : Caller m t) (p : Focus m t)

theorem step_bound (ht : TrueInput A) (s : Machine B) (f : Price) {k C : ℕ}
    (hw : width f p.script ≤ k) (ho : CallsFit o f k C) (hd : Dispatch.depth s.1 ≤ k) :
    (meterStep A bits o p s).reads ≤ stepLimit A.bits.length k C := by
  rcases s with ⟨r|⟨r,x⟩,s⟩
  · have hh := (locateRead_bound A ht.2.1 p r).trans
      (Nat.mul_le_mul (show r.length ≤ k from hd) (cap_mono ht.1))
    simp only [meterStep,locateRead_value,stepLimit]
    cases he : locate A p r with
    | none => exact (Nat.add_le_add_left hh _).trans (Nat.le_add_right ..)
    | some z =>
      exact Nat.add_le_add (Nat.add_le_add_left hh 1)
        (leaf_bound A bits o ht z.env r s z.script f ((locate_width A f _ _ _ he).trans hw) ho)
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_right ..)

def count : ℕ → Machine B → ℕ → Meter (Machine B)
  | 0,s,n => ⟨s,n⟩
  | i+1,s,n =>
    if halted s.1 then ⟨s,n⟩ else
      let z := meterStep A bits o p s
      count i z.value (n+z.reads)

theorem count_eq (i : ℕ) (s : Machine B) (n : ℕ) :
    (count A bits o p i s n).value = untilReturn A (get bits) (base A) (action o) p i s := by
  induction i generalizing s n with
  | zero => rfl
  | succ i ih =>
    rw [count,untilReturn]
    split
    · rfl
    rw [ih,meterStep_eq]

theorem count_bound (ht : TrueInput A) (i : ℕ) (s : Machine B) (n : ℕ)
    (f : Price) {k C : ℕ} (hw : width f p.script ≤ k) (ho : CallsFit o f k C)
    (hd : ∀ j, Dispatch.depth (Run.drive A (get bits) (base A) (action o) p j s).1 ≤ k) :
    (count A bits o p i s n).reads ≤ n+i*stepLimit A.bits.length k C := by
  induction i generalizing s n with
  | zero => simp [count]
  | succ i ih =>
    rw [count]
    split
    · exact Nat.le_add_right ..
    have hc := step_bound A bits o p ht s f hw ho (hd 0)
    have h' (j : ℕ) : Dispatch.depth (Run.drive A (get bits) (base A) (action o) p j
        (meterStep A bits o p s).value).1 ≤ k := by
      rw [meterStep_eq]
      exact hd (j+1)
    rw [Nat.succ_mul i (stepLimit A.bits.length k C)]
    exact (ih _ _ h').trans ((Nat.add_le_add_right (Nat.add_le_add_left hc n) _).trans_eq (by ac_rfl))

end Grid.Physical.Static.Charge
