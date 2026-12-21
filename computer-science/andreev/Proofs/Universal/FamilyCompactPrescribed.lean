import FamilyCompactCompiler
import UniversalInput
import UniversalJohnson
import PrescribedTime

namespace Andreev.Bit.Compact

open Andreev.Network Andreev.Projection Andreev.Unroll DG285.Membership.FieldInput DG285.Plane

variable (u : Family)

def Family.constant : ℕ := 97008000000 * u.factor

theorem Family.constant_pos : 0 < u.constant := by
  let s : CircuitSize := ⟨2, le_rfl⟩
  have bound := (u.lower s).trans (u.size s)
  have nonzero : u.factor ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at bound
    exact (by decide : ¬2 ≤ 0) bound
  exact Nat.mul_pos (by decide) (Nat.pos_of_ne_zero nonzero)

theorem Family.realGateBound (s : CircuitSize) :
    (u.gates s : ℝ) ≤ (2 * (u.factor : ℝ)) * (s.val : ℝ) * Real.logb 2 s.val := by
  have hs : (2 : ℝ) ≤ s.val := by exact_mod_cast s.property
  have hp : (0 : ℝ) < 2 := by norm_num
  have hb : (1 : ℝ) < 2 := by norm_num
  have hfloor : (2 : ℝ) ^ Nat.log 2 s.val ≤ s.val := by
    exact_mod_cast Nat.pow_log_le_self 2 (by have := s.property; omega : s.val ≠ 0)
  have hlo := Real.logb_le_logb_of_le hb (pow_pos hp _) hfloor
  rw [Real.logb_pow hp, Real.logb_self_eq_one hb, mul_one] at hlo
  have hlog1 : 1 ≤ Real.logb 2 (s.val : ℝ) := by
    simpa only [Real.logb_self_eq_one hb] using Real.logb_le_logb_of_le hb hp hs
  calc
    (u.gates s : ℝ) ≤ u.factor * ((s.val : ℝ) * ((Nat.log 2 s.val : ℝ) + 1)) := by
      exact_mod_cast u.size s
    _ ≤ u.factor * ((s.val : ℝ) * (2 * Real.logb 2 s.val)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hlo, hlog1])
        (by positivity)) (by positivity)
    _ = _ := by ring

theorem Family.roomBound (s : CircuitSize) {q k : ℕ} (hq : 2 ≤ q)
    (room : (u.constant : ℝ) * (s.val : ℝ) * Real.logb 2 s.val * Real.logb 2 q ≤
      min (k : ℝ) (Real.sqrt q)) :
    (48504000000 : ℝ) * (u.gates s : ℝ) * Real.logb 2 q ≤
      min (k : ℝ) (Real.sqrt q) := by
  have qtwo : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have qlog : 0 ≤ Real.logb 2 (q : ℝ) :=
    (Real.logb_pos (by norm_num) ((by norm_num : (1 : ℝ) < 2).trans_le qtwo)).le
  calc
    _ ≤ 48504000000 * ((2 * (u.factor : ℝ)) * (s.val : ℝ) * Real.logb 2 s.val) * Real.logb 2 q :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (u.realGateBound s) (by norm_num)) qlog
    _ = (u.constant : ℝ) * (s.val : ℝ) * Real.logb 2 s.val * Real.logb 2 q := by
      unfold Family.constant
      push_cast
      ring
    _ ≤ _ := room

theorem Family.overField (s : CircuitSize) (K : Type) [Field K] [Fintype K] (k : ℕ)
    (room : (u.constant : ℝ) * (s.val : ℝ) * Real.logb 2 s.val *
      Real.logb 2 (Fintype.card K) ≤ min (k : ℝ) (Real.sqrt (Fintype.card K)))
    (upper : k ≤ Fintype.card K / 3) :
    Nonempty (ReadableTable K k (u.circuit s).accepted) :=
  prescribed_field (s.property.trans (u.lower s)) (u.circuit s) le_rfl K
    (u.roomBound s Fintype.one_lt_card room) upper

theorem Family.interval :
    ∃ B : ℕ, ∀ (s : CircuitSize) (K : Type) [Field K] [Fintype K] (k : ℕ),
      (B : ℝ) * (s.val : ℝ)^2 * (Real.logb 2 s.val)^5 ≤ (Fintype.card K : ℝ) →
      johnson (Fintype.card K) ≤ k → k ≤ Fintype.card K / 3 →
      Nonempty (ReadableTable K k (u.circuit s).accepted) := by
  obtain ⟨B, room⟩ := universal_johnson_room u.constant
  exact ⟨B, fun s K _ _ k hq lo hi => u.overField s K k
    (room s.property Fintype.one_lt_card hq lo).1 hi⟩

/-- Turn the first compact program inputs into switches. The common table
input still contains only the size, field and degree cap. -/
def Family.setup (i : UniversalInput u.constant) : SwitchInput :=
  ⟨familyCount i.size, i.size.val, u.gates i.size, u.gates i.size, u.circuit i.size,
    i.size.property.trans (u.lower i.size), le_rfl, i.p, i.f, i.monic, i.k,
    u.roomBound i.size i.order i.room, i.upper⟩

theorem Family.setupTime :
    WordTime (@UniversalInput.word u.constant) (fun i => (u.setup i).word) := by
  let r (i : UniversalInput u.constant) := i.size
  have wd := WordTime.self (@UniversalInput.word u.constant)
  have s : WordTime (@UniversalInput.word u.constant) (fun i => sizeWord (r i)) := wd.left
  have c := s.trans (u.build.reindex r)
  have m := s.trans (u.gateCount.reindex r)
  have b := s.trans (familyCount_time.reindex r)
  exact (c.pair (m.pair wd.right)).pair (b.pair s)

theorem Family.shorter (i : UniversalInput u.constant) :
    i.word.length ≤ (u.setup i).word.length := by
  simp only [UniversalInput.word, SwitchInput.word, Family.setup, SwitchInput.base,
    BuildInput.word, sizeWord, wordPair_length, marks_length]
  omega

private theorem Family.extendSetup {I : Type*} {A : Type} [Fintype A]
    (front : I → UniversalInput u.constant) (tail : I → List A) :
    WordTime (fun z => wordPair (front z).word (tail z))
      (fun z => wordPair (u.setup (front z)).word (tail z)) := by
  have self := WordTime.self (fun z => wordPair (front z).word (tail z))
  exact (self.left.trans (u.setupTime.reindex front)).pair self.right

private theorem Family.extendShorter {A : Type}
    (front : UniversalInput u.constant) (tail : List A) :
    (wordPair front.word tail).length ≤ (wordPair (u.setup front).word tail).length := by
  simp only [wordPair_length]
  exact Nat.add_le_add_right (u.shorter front) _

variable (w : Construction)

abbrev UniversalAccept :=
  (i : UniversalInput u.constant) × (p : Fin (familyCount i.size) → Bool) ×
    {x : Fin i.size.val → Bool // (u.circuit i.size).accepted (Fin.append p x)}

abbrev UniversalFit :=
  (i : UniversalInput u.constant) × (p : Fin (familyCount i.size) → Bool) ×
    {P : BoundedPolynomial (AdjoinRoot i.f) i.k //
      ∀ a, ((w (u.setup i).base).programmed p).matrix a (P.val.eval a) = true}

variable {u w}

def UniversalAccept.toSwitch (z : UniversalAccept u) : SwitchAccept :=
  ⟨u.setup z.1, z.2.1, z.2.2⟩

def UniversalFit.toSwitch (z : UniversalFit u w) : SwitchFit w :=
  ⟨u.setup z.1, z.2.1, z.2.2⟩

noncomputable def UniversalAccept.payload (z : UniversalAccept u) :=
  wordPair (List.ofFn z.2.1) (List.ofFn z.2.2.val)

noncomputable def UniversalFit.payload (z : UniversalFit u w) :=
  wordPair (List.ofFn z.2.1) (bitTape (DG285.Membership.FieldInput.index z.1.f z.1.monic) z.2.2.val)

noncomputable def UniversalAccept.word (z : UniversalAccept u) :=
  wordPair z.1.word z.payload

noncomputable def UniversalFit.word (z : UniversalFit u w) :=
  wordPair z.1.word z.payload

/-- Four machines for the same table construction. Both maps accept only the
compact program prefix, and programming depends only on the source circuit
and the size bound. -/
structure UniversalOrder (u : Family) (w : Construction) : Prop where
  build : OrderTime (fun i => Q i.f) (@UniversalInput.word u.constant)
    (fun i => (u.setup i).base.output (w (u.setup i).base))
  program : OrderTime (fun i => i.size.val) ToProgram.word (fun i => List.ofFn i.compactBits)
  forward : OrderTime (fun z => Q z.1.f) (@UniversalAccept.word u)
    (fun z => bitTape (DG285.Membership.FieldInput.index z.1.f z.1.monic)
      (forwardPoly ((w (u.setup z.1).base).programmed z.2.1) z.2.2))
  inverse : OrderTime (fun z => Q z.1.f) (@UniversalFit.word u w)
    (fun z => List.ofFn (((w (u.setup z.1).base).programmed z.2.1).equiv z.2.2).val)

theorem Family.prescribedWith (u : Family) {w : Construction}
    (h : RepresentationTime id w) : UniversalOrder u w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (u.setupTime.trans (h.switchTable.reindex u.setup)).orderTime 21
      (fun i => (u.shorter i).trans (u.setup i).word_length)
  · exact ToProgram.compactTime.orderTime 10 ToProgram.word_length
  · have adapt : WordTime (@UniversalAccept.word u) (fun z => z.toSwitch.word) :=
      u.extendSetup Sigma.fst UniversalAccept.payload
    exact (adapt.trans (h.switchForward.reindex UniversalAccept.toSwitch)).orderTime 22
      (fun z => (u.extendShorter z.1 z.payload).trans z.toSwitch.word_length)
  · have adapt : WordTime (@UniversalFit.word u w) (fun z => z.toSwitch.word) :=
      u.extendSetup Sigma.fst UniversalFit.payload
    exact (adapt.trans (h.switchInverse.reindex UniversalFit.toSwitch)).orderTime 23
      (fun z => (u.extendShorter z.1 z.payload).trans z.toSwitch.word_length)

theorem Family.prescribed (u : Family) : ∃ w : Construction, 0 < u.constant ∧ UniversalOrder u w := by
  obtain ⟨w,h,_,_⟩ := prescribed_time
  exact ⟨w,u.constant_pos,u.prescribedWith h⟩

end Andreev.Bit.Compact

#print axioms Andreev.Bit.Compact.Family.realGateBound
#print axioms Andreev.Bit.Compact.Family.prescribedWith

#print axioms Andreev.Bit.Compact.Family.constant_pos
#print axioms Andreev.Bit.Compact.Family.roomBound
#print axioms Andreev.Bit.Compact.Family.overField
#print axioms Andreev.Bit.Compact.Family.interval
#print axioms Andreev.Bit.Compact.Family.setupTime
#print axioms Andreev.Bit.Compact.UniversalOrder
#print axioms Andreev.Bit.Compact.Family.prescribed
