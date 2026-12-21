import PaperLinearConstruct
import WideInverse
import AllValues
import OrderBound
import JumpCore

namespace Andreev.Bit.PaperLinear

open Polynomial Andreev.Projection Andreev.Trace.Jump

namespace Request

variable (r : Request)

abbrev Label := ↥r.val.space

abbrev FitPoly (w : r.Table) := Fit r.val.k w.marked

def bounded {w : r.Table} (P : r.FitPoly w) : BoundedPolynomial r.val.K r.val.k :=
  ⟨P.val, P.property.1⟩

noncomputable def labelWord (a : r.Label) :=
  numericTable (fun j =>
    let t := ((Numbering.fin r.val.m).prod (Numbering.fin r.val.u)).elem j
    r.val.primeNumber.rank (a.val t.1 t.2))

noncomputable def polyWord {w : r.Table} (P : r.FitPoly w) :=
  bitTape r.val.number.elem (r.bounded P)

noncomputable def cellWord (w : r.Table) :=
  List.ofFn (fun j =>
    let z := (r.val.number.prod r.val.number).elem j
    truthBit (z.2 ∈ w.marked z.1))

noncomputable def readWord (w : r.Table) :=
  numericTable (fun j =>
    let z := (((Numbering.fin r.val.m).prod r.val.number).prod (Numbering.fin r.val.u)).elem j
    r.val.primeNumber.rank (w.read z.1.1 z.1.2 z.2))

noncomputable def orbitWord (a : r.val.K) :=
  numericTable (fun j =>
    r.val.number.rank (representative r.val.number a (r.val.address j)))

/-- Lists in the full membership matrix, data row ranks, the two orbit
representative arrays, and the complete readout array for data rows. -/
noncomputable def output (w : r.Table) :=
  wordPair (r.cellWord w) (wordPair r.val.addressWord
    (wordPair (r.orbitWord r.val.left) (wordPair (r.orbitWord r.val.right) (r.readWord w))))

theorem labelWord_length (a : r.Label) : (r.labelWord a).length ≤ r.val.q ^ 2 := by
  rw [labelWord, numericTable_length, pow_two]
  exact Nat.mul_le_mul (r.val.entries_le_order r.property) r.val.prime_le_order

theorem polyWord_length {w : r.Table} (P : r.FitPoly w) : (r.polyWord P).length ≤ r.val.q ^ 2 := by
  rw [polyWord, bitTape_length, pow_two]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (r.val.cap_lt_order r.property))

theorem output_length (w : r.Table) : (r.output w).length ≤ 5 * r.val.q ^ 3 := by
  let q := r.val.q
  have hmq : r.val.m * q ≤ q*q := Nat.mul_le_mul_right _ r.val.rows_le_order
  have hp := r.val.prime_le_order
  have he := r.val.entries_le_order r.property
  have hread : r.val.m * q * r.val.u * r.val.p ≤ q*q*q := by
    calc
      _ = (r.val.m * r.val.u) * q * r.val.p := by ac_rfl
      _ ≤ q*q*q := Nat.mul_le_mul (Nat.mul_le_mul_right _ he) hp
  have hqq : q*q ≤ q*q*q :=
    Nat.le_mul_of_pos_right _ (r.val.hp.out.pos.trans_le hp)
  simp only [output, cellWord, Input.addressWord, orbitWord, readWord, wordPair_length,
    List.length_ofFn, numericTable_length, Numbering.prod]
  change q*q + (r.val.m*q + (r.val.m*q + (r.val.m*q +
    r.val.m*q*r.val.u*r.val.p))) ≤ 5*q^3
  rw [pow_succ, pow_two]
  omega

end Request

abbrev Construction := (r : Request) → r.Table

abbrev Labels := (r : Request) × r.Label

abbrev Fitting (w : Construction) := (r : Request) × r.FitPoly (w r)

/-- One machine constructs the table and two fixed machines implement the
coefficient-tape bijection at the same chosen table for every request. -/
structure Runtime (w : Construction) : Prop where
  table : OrderTime (fun r : Request => r.val.q) Request.word (fun r => r.output (w r))
  forward : OrderTime (fun z : Labels => z.1.val.q)
    (fun z => wordPair z.1.word (z.1.labelWord z.2))
    (fun z => z.1.polyWord ((w z.1).encode z.2))
  inverse : OrderTime (fun z : Fitting w => z.1.val.q)
    (fun z => wordPair z.1.word (z.1.polyWord z.2))
    (fun z => z.1.labelWord ((w z.1).encode.symm z.2))

private theorem pullTable {w : Construction}
    (time : WideTableTime Request.word (fun r => r.val.number)
      (fun r => Numbering.fin r.val.m) (fun r => r.val.primeNumber) w)
    {J B : Type} [Fintype B] {x : J → List B} (s : J → Request)
    (env : WordTime x (fun j => (s j).word)) :
    WideTableTime x (fun j => (s j).val.number)
      (fun j => Numbering.fin (s j).val.m) (fun j => (s j).val.primeNumber) (fun j => w (s j)) := by
  refine ⟨time.cells.pull s env, time.read.pull s env, ?_⟩
  intro L A _ y t a old data
  exact time.forward L (s ∘ t) a (old.trans (env.reindex t)) data

theorem runtime {w : Construction}
    (time : WideTableTime Request.word (fun r => r.val.number)
      (fun r => Numbering.fin r.val.m) (fun r => r.val.primeNumber) w) : Runtime w := by
  let s : Request → Input := Subtype.val
  have env : WordTime Request.word (fun r => (s r).word) := WordTime.self _
  have field := Input.fieldTime.pull s env
  have prime := Input.primeTime.pull s env
  have base := WordTime.self Input.word
  have parsed := WordTime.self Request.word
  have addr := Input.addressTime.pull s env
  have cap : WordTime Request.word (fun r => marks r.val.k) := parsed.right.left.right
  have rows : SizeTime Request.word (fun r => Numbering.fin r.val.m) := parsed.right.right.left.right
  have width : SizeTime Request.word (fun r => Numbering.fin r.val.u) := parsed.right.right.left.left
  have below (r : Request) : r.val.k < Fintype.card r.val.K :=
    (r.val.cap_lt_order r.property).trans_eq r.val.order_card.symm
  have lt : ValueTime Input.word Input.number Input.left := base.right.right.right.left
  have rt : ValueTime Input.word Input.number Input.right := base.right.right.right.right.left
  have left := (Input.orbitTime Input.left lt).pull s env
  have right := (Input.orbitTime Input.right rt).pull s env
  have table : WordTime Request.word (fun r => r.output (w r)) :=
    time.cells.pair (addr.pair (left.pair (right.pair time.read)))
  refine ⟨table.orderTime 12 (fun r => r.val.word_length r.property), ?_, ?_⟩
  · let arg (z : Labels) := wordPair z.1.word (z.1.labelWord z.2)
    have h := WordTime.self arg
    have old : WordTime arg (fun z => z.1.word) := h.left
    have data : MatrixTime arg (fun z => Numbering.fin z.1.val.m)
        (fun z => Numbering.fin z.1.val.u) (fun z => z.1.val.primeNumber)
        (fun z t j => z.2.val t j) := h.right
    have values := time.forward Labels (fun z => z.1) (fun z => z.2) old data
    have fld := field.pull (fun z : Labels => z.1) old
    have cut := old.trans (cap.reindex (fun z : Labels => z.1))
    have tape : WordTime arg (fun z => z.1.polyWord ((w z.1).encode z.2)) :=
      (@FieldTime.values_iff Labels _ _ arg (fun z => z.1.val.K)
        (fun z => inferInstanceAs (Field z.1.val.K)) (fun z => z.1.val.fieldFin)
        (fun z => z.1.val.number) (fun z => z.1.val.k)
        (fun z => z.1.bounded ((w z.1).encode z.2)) fld cut (fun z => below z.1)).mp values
    refine tape.orderTime 13 ?_
    intro z
    have hw := z.1.val.word_length z.1.property
    have ht := z.1.labelWord_length z.2
    simp only [arg, Request.word, wordPair_length]
    omega
  · let arg (z : Fitting w) := wordPair z.1.word (z.1.polyWord z.2)
    have h := WordTime.self arg
    have old : WordTime arg (fun z => z.1.word) := h.left
    have fld := field.pull (fun z : Fitting w => z.1) old
    have cut := old.trans (cap.reindex (fun z : Fitting w => z.1))
    have values := (@FieldTime.values_iff (Fitting w) _ _ arg (fun z => z.1.val.K)
      (fun z => inferInstanceAs (Field z.1.val.K)) (fun z => z.1.val.fieldFin)
      (fun z => z.1.val.number) (fun z => z.1.val.k)
      (fun z => z.1.bounded z.2) fld cut (fun z => below z.1)).mpr h.right
    have data := (pullTable time (fun z : Fitting w => z.1) old).inverse fld.size
      (prime.size.pull _ old) (width.pull _ old) (rows.pull _ old) (addr.pull _ old)
      (fun z => z.2) values
    have labels : WordTime arg (fun z => z.1.labelWord ((w z.1).encode.symm z.2)) := data
    refine labels.orderTime 13 ?_
    intro z
    have hw := z.1.val.word_length z.1.property
    have ht := z.1.polyWord_length z.2
    simp only [arg, Request.word, wordPair_length]
    omega

#print axioms Request.output_length
#print axioms runtime

end Andreev.Bit.PaperLinear
