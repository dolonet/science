import JumpTwo

namespace Andreev.Trace.Jump

open Polynomial

variable {K T Y A : Type} [Field K] {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
  {x : T → K} {values : A → T → Y} (d : TwoCaps p k x values)

theorem TwoCaps.restrict (R : T → Y → Prop) :
    ∃ e : TwoCaps p k x (fun a : {a : A // ∀ t, R t (values a t)} => values a.val),
      e.S = constrained d.S x d.read R := by
  obtain ⟨low, low_val⟩ := restrict_fit d.low x d.read values d.readLow R
  obtain ⟨high, high_val⟩ :=
    restrict_fit d.high x d.read (fun w => values w.1) (fun w => d.readHigh w.1 w.2) R
  obtain ⟨pair, pair_val⟩ := restrict_pair (B := K) (fun a => ∀ t, R t (values a t))
  have high_pair (a : {a : A // ∀ t, R t (values a t)}) (z : K) :
      ((pair.trans high) (a,z)).val = (d.high (a.val,z)).val := by
    change (high (pair (a,z))).val = _
    rw [high_val, pair_val]
  refine ⟨{
    S := constrained d.S x d.read R
    read := d.read
    low := low
    high := pair.trans high
    readLow := fun a t => ?_
    readHigh := fun a z t => ?_
    zero := fun a => ?_
    top := fun a z => ?_
    same := fun a z b t => ?_ }, rfl⟩
  · rw [low_val]
    exact d.readLow a.val t
  · rw [high_pair]
    exact d.readHigh a.val z t
  · rw [high_pair, low_val]
    exact d.zero a.val
  · rw [high_pair]
    exact d.top a.val z
  · rw [high_pair, high_pair]
    exact d.same a.val z b t

theorem TwoCaps.count [Fintype K] [Finite A] :
    Nat.card (Fit (k+1) d.S) = Fintype.card K * Nat.card (Fit k d.S) := by
  letI : Fintype A := Fintype.ofFinite A
  rw [← Nat.card_congr d.high, ← Nat.card_congr d.low]
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Nat.card_eq_fintype_card, Nat.mul_comm]

theorem TwoCaps.identical (a : A) :
    ∃ e : ZMod p ↪ Fit (k+1) d.S, ∀ b t, (e b).val.eval (x t) = (d.low a).val.eval (x t) := by
  let e : ZMod p ↪ Fit (k+1) d.S :=
    ⟨fun b => d.high (a, algebraMap (ZMod p) K b), fun _ _ he =>
      (algebraMap (ZMod p) K).injective (congrArg Prod.snd (d.high.injective he))⟩
  refine ⟨e, fun b t => ?_⟩
  change (d.high (a, algebraMap (ZMod p) K b)).val.eval (x t) = _
  simpa only [zero_add, d.zero] using d.same a 0 b t

#print axioms Andreev.Trace.Jump.TwoCaps.restrict
#print axioms Andreev.Trace.Jump.TwoCaps.count
#print axioms Andreev.Trace.Jump.TwoCaps.identical

end Andreev.Trace.Jump
