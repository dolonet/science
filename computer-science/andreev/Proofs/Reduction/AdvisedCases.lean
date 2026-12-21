import AdvisedTable
import GraphCases

namespace Andreev.Bit

open Andreev.Network

universe u

variable {I : Type u} {A : Type} [Fintype A]
  {V E D K : I → Type} [∀ i, Field (K i)]
  {H : ∀ i, Graph (V i) (E i) (D i)} {k : I → ℕ}
  {x : I → List A} {v : ∀ i, Numbering (V i)}
  {d : ∀ i, Numbering (D i)} {z : ∀ i, Numbering (K i)} {p : I → Prop}

/-- A timed test selects which branch supplies each graph's advice mask. -/
theorem AdvisedTable.cases (test : WordTime x (fun i => [truthBit (p i)]))
    (yes : AdvisedTable (fun i : {i // p i} => x i.val) (fun i => v i.val)
        (fun i => d i.val) (fun i => z i.val) (fun i => H i.val) (fun i => k i.val))
    (no : AdvisedTable (fun i : {i // ¬ p i} => x i.val) (fun i => v i.val)
        (fun i => d i.val) (fun i => z i.val) (fun i => H i.val) (fun i => k i.val)) :
    AdvisedTable x v d z H k := by
  classical
  obtain ⟨Uy, ry, hy⟩ := yes
  obtain ⟨Un, rn, hn⟩ := no
  let U (i : I) : Finset (K i) := if h : p i then Uy ⟨i, h⟩ else Un ⟨i, h⟩
  let w := fun i => withRows (x i) (z i) (U i)
  have readInput : WordTime w x := WordTime.fst x (fun i => rowMask (z i) (U i))
  refine ⟨U, GraphTableTime.cases (readInput.trans test) ?_ ?_⟩
  · have eq : (fun i : {i // p i} => w i.val) =
        (fun i : {i // p i} => withRows (x i.val) (z i.val) (Uy i)) := by
      funext i
      simp only [w, U, dif_pos i.property]
    rw [eq]
    exact ⟨ry, hy⟩
  · have eq : (fun i : {i // ¬ p i} => w i.val) =
        (fun i : {i // ¬ p i} => withRows (x i.val) (z i.val) (Un i)) := by
      funext i
      simp only [w, U, dif_neg i.property]
    rw [eq]
    exact ⟨rn, hn⟩

/-- A table already timed on the original input can ignore an empty advice mask. -/
theorem AdvisedTable.ofTimed {r : ∀ i, GraphTable (H i) (K i) (k i)}
    (time : GraphTableTime x v d z r) : AdvisedTable x v d z H k := by
  let U (i : I) : Finset (K i) := ∅
  have readInput : WordTime (fun i => withRows (x i) (z i) (U i)) x :=
    WordTime.fst x (fun i => rowMask (z i) (U i))
  refine ⟨U, r, time.address.pull id readInput, time.cells.pull id readInput,
    time.bits.pull id readInput, ?_⟩
  intro J G _ w s f env colors
  exact time.forward J s f (env.trans (readInput.reindex s)) colors

end Andreev.Bit

#print axioms Andreev.Bit.AdvisedTable.cases
#print axioms Andreev.Bit.AdvisedTable.ofTimed
