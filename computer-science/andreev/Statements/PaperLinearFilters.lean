import PaperLinearTime
import PaperLinearFilterRanks
import JumpRestrict
import VectorRows

namespace Andreev.Bit.PaperLinear

open Polynomial Andreev.Trace.Jump

/-- A later filter supplies the allowed labels at each data row as a
complete truth table. There is one bit per row and prime-field vector. -/
structure LateFilter where
  request : Request
  allowed : Fin request.val.m → (Fin request.val.u → ZMod request.val.p) → Prop

namespace LateFilter

variable (i : LateFilter)

abbrev labelNumber := primeVectors i.request.val.p i.request.val.u

abbrev maskNumber := (Numbering.fin i.request.val.m).prod i.labelNumber

noncomputable def mask :=
  List.ofFn (fun j =>
    let z := i.maskNumber.elem j
    truthBit (i.allowed z.1 z.2))

noncomputable def word := wordPair i.request.word i.mask

theorem mask_length : i.mask.length = i.request.val.m * i.request.val.p ^ i.request.val.u :=
  List.length_ofFn _

theorem labels_le_order (r : Request) : r.val.p ^ r.val.u ≤ r.val.q :=
  Nat.pow_le_pow_right r.val.hp.out.pos r.val.width_lt.le

theorem word_length : i.word.length ≤ 13 * i.request.val.q ^ 2 := by
  have bound := Nat.mul_le_mul i.request.val.rows_le_order (labels_le_order i.request)
  have before := i.request.val.word_length i.request.property
  rw [word, wordPair_length, mask_length, pow_two] at *
  change i.request.word.length ≤ 12 * (i.request.val.q * i.request.val.q) at before
  omega

end LateFilter

private theorem requested_vector_order :
    WordTime Request.word (fun r => marks (r.val.p ^ r.val.u)) := by
  have input := WordTime.self Request.word
  refine WordTime.powBounded Polynomial.X input.left.left input.right.right.left.left
    (fun r => r.val.hp.out.pos) ?_
  intro r
  rw [Polynomial.eval_X]
  apply (LateFilter.labels_le_order r).trans
  change r.val.q ≤ r.val.word.length
  simp only [Input.word, wordPair_length, marks_length]
  omega

noncomputable def filteredCells (w : Construction) (i : LateFilter) :=
  List.ofFn (fun j =>
    let z := (i.request.val.number.prod i.request.val.number).elem j
    truthBit (z.2 ∈ constrained (w i.request).marked i.request.val.address
      (w i.request).read i.allowed z.1))

/-- The mask is supplied after the table is chosen. The output is the
entire constrained membership matrix for that exact original table. -/
def FilterRuntime (w : Construction) : Prop :=
  OrderTime (fun i : LateFilter => i.request.val.q) LateFilter.word (filteredCells w)

theorem filter_runtime {w : Construction}
    (time : WideTableTime Request.word (fun r => r.val.number)
      (fun r => Numbering.fin r.val.m) (fun r => r.val.primeNumber) w) :
    FilterRuntime w := by
  let req := LateFilter.request
  let orig (r : Request) := r.val
  have raw := WordTime.self Request.word
  have field := Input.fieldTime.pull orig raw
  have addr := Input.addressTime.pull orig raw
  have rows : SizeTime Request.word (fun r => Numbering.fin r.val.m) :=
    raw.right.right.left.right
  have width : WordTime Request.word (fun r => marks r.val.u) :=
    raw.right.right.left.left
  have rank := vectorMap (rows.prod field.size) raw.left.left width requested_vector_order time.read
  have input := WordTime.self LateFilter.word
  have old : WordTime LateFilter.word (fun i => (req i).word) := input.left
  have mask : TestTime LateFilter.word LateFilter.maskNumber (fun i z => i.allowed z.1 z.2) :=
    input.right
  have cells : TestTime LateFilter.word
      (fun i => ((req i).val.number).prod ((req i).val.number))
      (fun i z => z.2 ∈ constrained (w (req i)).marked (req i).val.address (w (req i)).read
        i.allowed z.1) := by
    refine TestTime.build _ ((field.size.prod field.size).pull req old) ?_
    intro J B _ y s p env hp
    let r := req ∘ s
    have base : WordTime y (fun j => (r j).word) := env.trans (old.reindex s)
    have fld := field.size.pull r base
    have rowSize := rows.pull r base
    have a := hp.fst fld
    have b := hp.snd fld
    have allowed : TestTime y (fun j => Numbering.fin (r j).val.m)
        (fun j t => (r j).val.address t = (p j).1 →
          (s j).allowed t ((w (r j)).read t (p j).2)) := by
      refine TestTime.build _ rowSize ?_
      intro L C _ z t row read hrow
      let i := r ∘ t
      let src := s ∘ t
      have fromLate : WordTime z (fun l => (src l).word) := read.trans (env.reindex t)
      have fromBase : WordTime z (fun l => (i l).word) := read.trans (base.reindex t)
      have size := field.size.pull i fromBase
      have labels : SizeTime z (fun l => (src l).labelNumber) :=
        fromBase.trans (requested_vector_order.reindex i)
      have x := (addr.pull i fromBase).apply size hrow
      have v := (rank.pull i fromBase).apply labels (hrow.pair (b.pull t read) size)
      exact (x.eq (a.pull t read)).truthImplies
        ((mask.pull src fromLate).apply (hrow.pair v labels))
    exact ((time.cells.pull r base).apply hp).truthAnd (allowed.all rowSize)
  exact (show WordTime LateFilter.word (filteredCells w) from cells).orderTime 13 LateFilter.word_length

#print axioms LateFilter.mask_length
#print axioms filter_runtime

end Andreev.Bit.PaperLinear
