import InverseNumber
import WordSum

namespace Andreev.Bit

variable {I : Type*} {A B : Type} [Fintype A] [Fintype B] {x : I → List A} {y : I → List B}
  {p q : I → Prop}

theorem WordTime.ofDecide [∀ i, Decidable (p i)]
    (hp : WordTime x (fun i => [decide (p i)])) :
    WordTime x (fun i => [truthBit (p i)]) := by
  refine hp.congr (fun _ => rfl) ?_
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp

theorem WordTime.truthCases (hp : WordTime x (fun i => [truthBit (p i)]))
    (yes : WordTime (fun i : {i // p i} => x i.val) (fun i => y i.val))
    (no : WordTime (fun i : {i // ¬p i} => x i.val) (fun i => y i.val)) :
    WordTime x y := by
  refine hp.cases ?_ ?_
  · exact yes.reindex (fun i : {i // truthBit (p i) = true} => ⟨i.val,(truthBit_iff _).mp i.property⟩)
  · exact no.reindex (fun i : {i // truthBit (p i) = false} => ⟨i.val,fun h =>
      Bool.eq_false_iff.mp i.property ((truthBit_iff _).mpr h)⟩)

theorem WordTime.truthAnd (hp : WordTime x (fun i => [truthBit (p i)]))
    (hq : WordTime x (fun i => [truthBit (q i)])) :
    WordTime x (fun i => [truthBit (p i ∧ q i)]) := by
  refine hp.truthCases ?_ ?_
  · exact (hq.reindex Subtype.val).congr (fun _ => rfl)
      (fun i => by simp [i.property])
  · refine (WordTime.fixed _ [false]).congr (fun _ => rfl) ?_
    intro i
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [i.property]

theorem WordTime.truthNot (hp : WordTime x (fun i => [truthBit (p i)])) :
    WordTime x (fun i => [truthBit (¬p i)]) := by
  refine hp.truthCases ?_ ?_
  · refine (WordTime.fixed _ [false]).congr (fun _ => rfl) ?_
    intro i
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [i.property]
  · refine (WordTime.fixed _ [true]).congr (fun _ => rfl) ?_
    intro i
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [i.property]

theorem WordTime.truthCount (hp : WordTime x (fun i => [truthBit (p i)])) :
    WordTime x (fun i => marks (if truthBit (p i) then 1 else 0)) := by
  refine (hp.cond (WordTime.fixed x (marks 1)) (WordTime.fixed x (marks 0))).congr
    (fun _ => rfl) ?_
  intro i
  cases h : truthBit (p i) <;> simp [h]

#print axioms WordTime.ofDecide
#print axioms WordTime.truthCases
#print axioms WordTime.truthAnd
#print axioms WordTime.truthNot
#print axioms WordTime.truthCount

end Andreev.Bit
