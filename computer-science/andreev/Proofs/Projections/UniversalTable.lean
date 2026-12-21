import UniversalJohnson
import UniversalMaps

namespace Andreev.Bit

open Andreev.Network Andreev.Projection DG285.Membership.FieldInput DG285.Plane

variable (u : UniversalFamily)

/-- Programming depends only on the source circuit and size bound. The
table is constructed from the field, its order, the cap and the size bound. -/
structure UniversalOrder (u : UniversalFamily) (w : Construction) : Prop where
  build : OrderTime (fun i => Q i.f) (@UniversalInput.word u.constant)
    (fun i => (u.setup i).base.output (w (u.setup i).base))
  program : OrderTime (fun i => i.size.val) ToProgram.word (fun i => List.ofFn i.bits)
  forward : OrderTime (fun z => Q z.1.f) (@UniversalAccept.word u)
    (fun z => bitTape (index z.1.f z.1.monic)
      (forwardPoly ((w (u.setup z.1).base).programmed z.2.1) z.2.2))
  inverse : OrderTime (fun z => Q z.1.f) (@UniversalFit.word u w)
    (fun z => List.ofFn (((w (u.setup z.1).base).programmed z.2.1).equiv z.2.2).val)

theorem UniversalFamily.constant_pos : 0 < u.constant := by
  let s : CircuitSize := ⟨2,le_rfl⟩
  have bound := (u.lower s).trans (u.size s)
  have nz : u.factor ≠ 0 := by
    intro eq
    rw [eq, zero_mul] at bound
    exact (by decide : ¬2 ≤ 0) bound
  exact Nat.mul_pos (by decide) (Nat.pos_of_ne_zero nz)

theorem UniversalFamily.overField (s : CircuitSize) (K : Type) [Field K] [Fintype K] (k : ℕ)
    (room : (u.constant : ℝ) * (s.val : ℝ) * Real.logb 2 s.val *
      Real.logb 2 (Fintype.card K) ≤ min (k : ℝ) (Real.sqrt (Fintype.card K)))
    (upper : k ≤ Fintype.card K / 3) :
    Nonempty (ReadableTable K k (u.circuit s).accepted) := by
  apply prescribed_field (s.property.trans (u.lower s)) (u.circuit s) le_rfl K _ upper
  have two : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have pos : 0 < Real.logb 2 (Fintype.card K) :=
    Real.logb_pos (by norm_num) ((by norm_num : (1 : ℝ) < 2).trans_le two)
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (family_bound u s) (by norm_num : (0 : ℝ) ≤ 48504000000)) pos.le
  refine h.trans (le_trans ?_ room)
  unfold UniversalFamily.constant
  push_cast
  exact le_of_eq (by ring)

theorem UniversalFamily.interval :
    ∃ B : ℕ, ∀ (s : CircuitSize) (K : Type) [Field K] [Fintype K] (k : ℕ),
      (B : ℝ) * (s.val : ℝ)^2 * (Real.logb 2 s.val)^5 ≤ (Fintype.card K : ℝ) →
      johnson (Fintype.card K) ≤ k → k ≤ Fintype.card K / 3 →
      Nonempty (ReadableTable K k (u.circuit s).accepted) := by
  obtain ⟨B,h⟩ := universal_johnson_room u.constant
  exact ⟨B,fun s K _ _ k hq lo hi => u.overField s K k
    (h s.property Fintype.one_lt_card hq lo).1 hi⟩

/-- One table per prescribed field and size, before choosing a program.
The family includes the exact padded acceptance and the size bounds for
the circuit, program and every fixed setting. -/
theorem prescribed_universal : ∃ (v : UniversalFamily) (w : Construction),
    0 < v.constant ∧ UniversalOrder v w := by
  obtain ⟨v⟩ := universal_circuit
  obtain ⟨w,h,_,_⟩ := prescribed_time
  exact ⟨v,w,v.constant_pos,v.buildTime h,ToProgram.order,v.forwardTime h,v.inverseTime h⟩

#print axioms UniversalOrder
#print axioms UniversalFamily.constant_pos
#print axioms UniversalFamily.overField
#print axioms UniversalFamily.interval
#print axioms prescribed_universal

end Andreev.Bit
