import MatrixTime
import ReadDigit
import SearchNumber
import PrimeOps

namespace Andreev.Bit.PaperLinear

open Polynomial DG285.Membership.FieldInput

/-- Prime-field vectors are numbered in little-endian base p. -/
def primeVectors (p d : ℕ) [Fact p.Prime] : Numbering (Fin d → ZMod p) :=
  Numbering.ofEquiv (DG285.Membership.FieldInput.digits p d)

section

universe v

variable {I : Type v} {A : Type} [Fintype A] {x : I → List A}
  {p d : I → ℕ} [∀ i, Fact (p i).Prime]

theorem vectorCoordinates
    (base : WordTime x (fun i => marks (p i)))
    (width : WordTime x (fun i => marks (d i)))
    (order : WordTime x (fun i => marks (p i ^ d i))) :
    MatrixTime x (fun i => primeVectors (p i) (d i)) (fun i => Numbering.fin (d i))
      (fun i => Numbering.ofEquiv (primeIndex (p i))) (fun _ z j => z j) := by
  refine MatrixTime.build _ order width base ?_
  intro J B _ y s a j env ha hj
  let rank (t : J) := (primeVectors (p (s t)) (d (s t))).rank (a t)
  have read := WordTime.representativeCoeff (p := fun t => p (s t))
    (d := fun t => d (s t)) (j := fun t => (j t).val) rank
    (env.trans (base.reindex s)) (env.trans (width.reindex s)) (env.trans (order.reindex s)) ha hj
  refine read.congr (fun _ => rfl) ?_
  intro t
  change marks ((representative (DG285.Membership.FieldInput.digits _ _ (rank t))).coeff
    (j t).val).val = marks (a t (j t)).val
  have eq := coefficient_value (p (s t)) (d (s t)) (rank t) (j t).val
  rw [if_pos (j t).isLt, ← digit_value _ _ _ (j t)] at eq
  have recover :
      DG285.Membership.FieldInput.digits _ _ (rank t) = a t :=
    (primeVectors (p (s t)) (d (s t))).elem.apply_symm_apply _
  rw [eq, recover]

/-- Recover a vector rank from a timed coordinate array. Enumeration
visits p^d possible values and compares each candidate coordinatewise. -/
theorem vectorMap {V : I → Type} {e : ∀ i, Numbering (V i)} (domain : SizeTime x e)
    (base : WordTime x (fun i => marks (p i)))
    (width : WordTime x (fun i => marks (d i)))
    (order : WordTime x (fun i => marks (p i ^ d i)))
    {f : ∀ i, V i → Fin (d i) → ZMod (p i)}
    (data : MatrixTime x e (fun i => Numbering.fin (d i))
      (fun i => Numbering.ofEquiv (primeIndex (p i))) f) :
    MapTime x e (fun i => primeVectors (p i) (d i)) f := by
  have digits := vectorCoordinates base width order
  refine MapTime.build _ domain order ?_
  intro J B _ y s a env ha
  have size : SizeTime y (fun j => primeVectors (p (s j)) (d (s j))) :=
    env.trans (order.reindex s)
  have test : TestTime y (fun j => primeVectors (p (s j)) (d (s j)))
      (fun j c => c = f (s j) (a j)) := by
    refine TestTime.build _ size ?_
    intro L C _ z t b old hb
    let r := s ∘ t
    have oldInput : WordTime z (fun l => x (r l)) := old.trans (env.reindex t)
    have cols : SizeTime z (fun l => Numbering.fin (d (r l))) :=
      oldInput.trans (width.reindex r)
    have testCoords : TestTime z (fun l => Numbering.fin (d (r l)))
        (fun l j => b l j = f (r l) (a (t l)) j) := by
      refine TestTime.build _ cols ?_
      intro M G _ q u j newer hj
      let i := r ∘ u
      have input : WordTime q (fun k => x (i k)) := newer.trans (oldInput.reindex u)
      have cap : SizeTime q (fun k => Numbering.fin (d (i k))) := cols.pull u newer
      have prime : SizeTime q (fun k => Numbering.ofEquiv (primeIndex (p (i k)))) :=
        input.trans (base.reindex i)
      have supplied := (digits.pull i input).apply cap prime (hb.pull u newer) hj
      have actual := (data.pull i input).apply cap prime ((ha.pull t old).pull u newer) hj
      exact supplied.eq actual
    refine (testCoords.all cols).congr (fun _ => rfl) ?_
    intro l
    congr 1
    exact congrArg truthBit (propext ⟨fun h => _root_.funext h, fun h j => congrFun h j⟩)
  let existsValue (j : J) : ∃ c, c = f (s j) (a j) := ⟨_, rfl⟩
  refine (test.first size existsValue).congr (fun _ => rfl) ?_
  intro j
  exact congrArg (fun z => marks ((primeVectors (p (s j)) (d (s j))).rank z).val)
    ((primeVectors (p (s j)) (d (s j))).first_spec _ (existsValue j))

end

#print axioms vectorCoordinates
#print axioms vectorMap

end Andreev.Bit.PaperLinear
