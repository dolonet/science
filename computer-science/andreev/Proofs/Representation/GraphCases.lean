import GraphTable
import GenerateColor
import AllValues
import BuildInput

namespace Andreev.Bit

open Andreev.Network

universe u

variable {I : Type u} {A : Type} [Fintype A]
  {V E D K : I → Type} [∀ i, Field (K i)]
  {H : ∀ i, Graph (V i) (E i) (D i)} {k : I → ℕ}
  {x : I → List A} {v : ∀ i, Numbering (V i)}
  {d : ∀ i, Numbering (D i)} {z : ∀ i, Numbering (K i)} {p : I → Prop}

/-- Use a timed test to combine two families of graph tables and their timing proofs. -/
theorem GraphTableTime.cases (test : WordTime x (fun i => [truthBit (p i)]))
    (yes : ∃ r : ∀ i : {i // p i}, GraphTable (H i.val) (K i.val) (k i.val),
      GraphTableTime (fun i : {i // p i} => x i.val) (fun i => v i.val)
        (fun i => d i.val) (fun i => z i.val) r)
    (no : ∃ r : ∀ i : {i // ¬p i}, GraphTable (H i.val) (K i.val) (k i.val),
      GraphTableTime (fun i : {i // ¬p i} => x i.val) (fun i => v i.val)
        (fun i => d i.val) (fun i => z i.val) r) :
    ∃ r : ∀ i, GraphTable (H i) (K i) (k i), GraphTableTime x v d z r := by
  classical
  obtain ⟨ry, hy⟩ := yes
  obtain ⟨rn, hn⟩ := no
  let r (i : I) : GraphTable (H i) (K i) (k i) :=
    if h : p i then ry ⟨i, h⟩ else rn ⟨i, h⟩
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · unfold MapTime
    refine test.truthCases ?_ ?_
    · exact WordTime.congr hy.address (fun _ => rfl) (fun i => by
        simp only [r, dif_pos i.property])
    · exact WordTime.congr hn.address (fun _ => rfl) (fun i => by
        simp only [r, dif_neg i.property])
  · unfold TestTime
    refine test.truthCases ?_ ?_
    · exact WordTime.congr hy.cells (fun _ => rfl) (fun i => by
        simp only [r, dif_pos i.property])
    · exact WordTime.congr hn.cells (fun _ => rfl) (fun i => by
        simp only [r, dif_neg i.property])
  · unfold TestTime
    refine test.truthCases ?_ ?_
    · exact WordTime.congr hy.bits (fun _ => rfl) (fun i => by
        simp only [r, dif_pos i.property])
    · exact WordTime.congr hn.bits (fun _ => rfl) (fun i => by
        simp only [r, dif_neg i.property])
  · intro J G _ w s f env colors
    unfold MapTime
    refine (env.trans (test.reindex s)).truthCases ?_ ?_
    · let sy (j : {j // p (s j)}) : {i // p i} := ⟨s j.val, j.property⟩
      have branch := hy.forward _ sy (fun j => f j.val)
        (env.reindex Subtype.val) (WordTime.reindex colors Subtype.val)
      exact WordTime.congr branch (fun _ => rfl) (fun j => by
        have table : r (s j.val) = ry (sy j) := dif_pos j.property
        dsimp only
        rw [table])
    · let sn (j : {j // ¬p (s j)}) : {i // ¬p i} := ⟨s j.val, j.property⟩
      have branch := hn.forward _ sn (fun j => f j.val)
        (env.reindex Subtype.val) (WordTime.reindex colors Subtype.val)
      exact WordTime.congr branch (fun _ => rfl) (fun j => by
        have table : r (s j.val) = rn (sn j) := dif_neg j.property
        dsimp only
        rw [table])

#print axioms GraphTableTime.cases

end Andreev.Bit
