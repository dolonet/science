import PaperLinearOrbits
import BuildField
import ColorCoordinates
import PrimeEmbed

namespace Andreev.Bit.PaperLinear

open Polynomial Andreev.Trace DG285.Membership.FieldInput

/-- Field coefficients, numbered data rows, and two action parameters.
The remaining fields express validity of these data. -/
structure Input where
  p : ℕ
  [hp : Fact p.Prime]
  f : Polynomial (ZMod p)
  monic : f.Monic
  [irr : Fact (Irreducible f)]
  k : ℕ
  u : ℕ
  width_pos : 0 < u
  width_lt : u < f.natDegree
  m : ℕ
  rows_pos : 0 < m
  address : Fin m → AdjoinRoot f
  address_inj : Function.Injective address
  left : AdjoinRoot f
  right : AdjoinRoot f
  left_ne_zero : left ≠ 0
  right_ne_zero : right ≠ 0
  left_regular : ∀ t, Regular left (address t)
  right_regular : ∀ t, Regular right (address t)

attribute [instance] Input.hp Input.irr

namespace Input

variable (i : Input)

abbrev K := AdjoinRoot i.f

noncomputable instance fieldFin : Fintype i.K := residueFintype i.f i.monic

noncomputable instance fieldDec : DecidableEq i.K := Classical.decEq _

instance fieldChar : CharP i.K i.p :=
  charP_of_injective_algebraMap' (ZMod i.p) i.K i.p

instance rowsNonempty : Nonempty (Fin i.m) := ⟨⟨0, i.rows_pos⟩⟩

abbrev q := Q i.f

abbrev h := i.f.natDegree

noncomputable def number : Numbering i.K := Numbering.ofEquiv (index i.f i.monic)

def primeNumber : Numbering (ZMod i.p) := Numbering.ofEquiv (primeIndex i.p)

noncomputable def leftRows :=
  orbitRows i.number i.left i.address i.left_ne_zero i.left_regular

noncomputable def rightRows :=
  orbitRows i.number i.right i.address i.right_ne_zero i.right_regular

noncomputable def space : Submodule (ZMod i.p) (Fin i.m → Fin i.u → ZMod i.p) :=
  labels (ZMod i.p) (Fin i.u → ZMod i.p) i.leftRows.i i.rightRows.i

noncomputable def degree : ℕ := 3 * FiniteDimensional.finrank (ZMod i.p) i.space + i.m

/-- The three numeric promises in Lemma 11. The degree is computed from
the label space, and is absent from the construction word. -/
def Valid : Prop :=
  i.degree ≤ i.p ^ ((i.h - 1) / 2) ∧
  (i.p - 1) * i.degree ≤ i.k + 1 ∧
  i.h * ((i.p - 1) * i.degree) + i.m + i.k ≤ i.q

noncomputable def addressWord :=
  numericTable (fun t => i.number.rank (i.address t))

noncomputable def word :=
  wordPair (wordPair (marks i.p) (wordPair (marks i.h) (numericTable (lowerArray i.f))))
    (wordPair (wordPair (marks i.q) (marks i.k))
      (wordPair (wordPair (marks i.u) (marks i.m))
        (wordPair (marks (i.number.rank i.left).val)
          (wordPair (marks (i.number.rank i.right).val) i.addressWord))))

theorem order_card : Fintype.card i.K = i.q :=
  card_residue i.f i.monic

theorem dimension_le_order : i.h ≤ i.q :=
  (Nat.lt_pow_self i.hp.out.one_lt i.h).le

theorem prime_le_order : i.p ≤ i.q :=
  Nat.le_self_pow i.irr.out.natDegree_pos.ne' _

theorem rows_le_order : i.m ≤ i.q := by
  have hc := Fintype.card_le_of_injective i.address i.address_inj
  simpa only [Fintype.card_fin, order_card] using hc

theorem cap_lt_order (hi : i.Valid) : i.k < i.q := by
  calc
    i.k < i.m + i.k := by have := i.rows_pos; omega
    _ ≤ i.h * ((i.p - 1) * i.degree) + i.m + i.k :=
      Nat.add_le_add_right (Nat.le_add_left _ _) _
    _ ≤ i.q := hi.2.2

theorem entries_le_order (hi : i.Valid) : i.m * i.u ≤ i.q := by
  have hm : i.m ≤ i.degree := by unfold degree; omega
  have hp : 1 ≤ i.p - 1 := by have := i.hp.out.one_lt; omega
  have hb : i.m ≤ (i.p - 1) * i.degree := by
    simpa using Nat.mul_le_mul hp hm
  have he : i.u * i.m ≤ i.h * ((i.p - 1) * i.degree) :=
    Nat.mul_le_mul i.width_lt.le hb
  rw [Nat.mul_comm i.m i.u]
  exact he.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hi.2.2))

theorem word_length (hi : i.Valid) : i.word.length ≤ 12 * i.q ^ 2 := by
  have hp := i.prime_le_order
  have hd := i.dimension_le_order
  have hm := i.rows_le_order
  have hu := i.width_lt.le.trans hd
  have hk := (i.cap_lt_order hi).le
  have hl := (i.number.rank i.left).isLt.le
  have hr := (i.number.rank i.right).isLt.le
  have hq : i.q ≤ i.q * i.q :=
    Nat.le_mul_of_pos_left _ (i.hp.out.pos.trans_le hp)
  have hc := Nat.mul_le_mul hd hp
  have ha := Nat.mul_le_mul hm (Nat.le_refl i.q)
  simp only [word, addressWord, wordPair_length, marks_length, numericTable_length]
  change i.p + (i.h + i.h * i.p) + (i.q + i.k +
    (i.u + i.m + ((i.number.rank i.left).val + ((i.number.rank i.right).val + i.m * i.q)))) ≤
      12 * i.q ^ 2
  change (i.number.rank i.left).val ≤ i.q at hl
  change (i.number.rank i.right).val ≤ i.q at hr
  rw [pow_two]
  omega

theorem fieldTime : FieldTime word number := by
  have data := WordTime.self word
  exact extension_field_time (p := Input.p) (f := Input.f) Input.monic
    data.left.left data.left.right.left data.left.right.right data.right.left.left

theorem primeTime : FieldTime word primeNumber :=
  prime_field_time (p := Input.p) (WordTime.self word).left.left

theorem addressTime : MapTime word (fun i => Numbering.fin i.m) number address :=
  (WordTime.self word).right.right.right.right.right

theorem orbitTime (a : ∀ i : Input, i.K) (act : ValueTime word number a) :
    MapTime word (fun i => Numbering.fin i.m) number
      (fun i t => representative i.number (a i) (i.address t)) := by
  refine MapTime.build _ (WordTime.self word).right.right.left.right fieldTime.size ?_
  intro J B _ x s t env ht
  have field := fieldTime.pull s env
  exact representative_time field (act.pull s env)
    ((addressTime.pull s env).apply field.size ht)

end Input

#print axioms Input.word_length
#print axioms Input.orbitTime

end Andreev.Bit.PaperLinear
