import PackWeights
import StampUnique
import StampChild

namespace Andreev.Bit

open DG29.TraceControls Andreev.Two Andreev.Two.Affine

namespace BitFrame

variable {F : Type} [Field F] [Algebra Bit F] [DecidableEq F] [CharP F 2]
  {m s d : ℕ}

theorem reads_check (e : BitFrame F m) (x : PackPoint s d ↪ F)
    (hx : ∀ i, x i = e.address i) (f : PackPoint s d → F) (j : Fin s) :
    e.reads x f (.inr (.inr j)) = f (.inl j) := by
  rw [reads, targetMap_inactive _ _ _ _ _ _ _ _ _ (by intros; simp [blockPoint]),
    neighbors_apply]
  have read : (e.translate d true).act (finiteSites x (.inr (.inr j))) =
      finiteSites x (.inl j) := by
    change (slide (e.alpha ^ (d + 7))).act (some (x (.inr (.inr j)))) = some (x (.inl j))
    have step : e.alpha ^ (d + 7) - x (.inr (.inr j)) = x (.inl j) := by
      rw [hx, hx]
      exact (e.stamp_check (rootSite d j.val)).symm
    rw [slide_act, step]
    rw [step]
    exact fun h => Sum.noConfusion (x.injective h)
  simp [Fintype.sum_bool, oldWeight, read, siteValue_at]

theorem neighbors_block (e : BitFrame F m) (x : PackPoint s d ↪ F)
    (hx : ∀ i, x i = e.address i) (hm : d + 9 ≤ m) (f : PackPoint s d → F)
    (a : PackSite d) :
    neighbors (finiteSites x) (e.translate d) e.oldWeight f (blockPoint s d a) =
      e.alpha ^ (16 * packSlots d) * privateValue f a := by
  have stamp := e.stamp_injective hm
  have read : (e.translate d false).act (finiteSites x (blockPoint s d a)) =
      some (e.stamp a true false) := by
    change (slide (e.alpha ^ (d + 6))).act (some (x (blockPoint s d a))) = _
    rw [hx]
    change (slide (e.alpha ^ (d + 6))).act (some (e.stamp a false false)) = _
    rw [slide_act, ← e.stamp_data]
    rw [← e.stamp_data]
    intro h
    have eq : (a, true, false) = (a, false, false) := stamp h
    exact Bool.noConfusion (congrArg (fun p => p.2.1) eq)
  rw [neighbors_apply, Fintype.sum_bool, read]
  simp only [blockPoint, Function.Embedding.coeFn_mk, oldWeight, Bool.false_eq_true,
    if_false, if_true, zero_mul, add_zero, zero_add]
  congr 1
  unfold siteValue privateValue
  simp only [Fintype.sum_sum_type, finiteSites, Function.Embedding.coeFn_mk, Option.some.injEq, hx]
  have marked (i : PackPoint s d) :
      e.stamp a true false = e.address i ↔ (a, true, false) = markPoint i :=
    @Function.Injective.eq_iff (PackSite d × Bool × Bool) F
      (fun p => e.stamp p.1 p.2.1 p.2.2) stamp (a, true, false) (markPoint i)
  simp [marked, markPoint, eq_comm]

end BitFrame

#print axioms Andreev.Bit.BitFrame.reads_check
#print axioms Andreev.Bit.BitFrame.neighbors_block

end Andreev.Bit
