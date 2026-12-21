import TraceOrder
import TruthTime

namespace Andreev.Bit

open DG29.TraceControls

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Algebra Bit (K i)]
  {k : ∀ i, Numbering (K i)} {cap s : I → ℕ} {num : Numbering Bit}
  {p : I → Prop}

/-- Split each of the four algorithms on the same computable predicate. -/
theorem TraceOrder.cases (test : WordTime x (fun i => [truthBit (p i)]))
    {r : ∀ i, TraceSolution (K i) (s i) (cap i)}
    (yes : TraceOrder (fun i : {i // p i} => x i.val)
      (fun i => k i.val) num (fun i => r i.val))
    (no : TraceOrder (fun i : {i // ¬ p i} => x i.val)
      (fun i => k i.val) num (fun i => r i.val)) : TraceOrder x k num r := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · unfold SizeTime
    exact test.truthCases yes.listing.size no.listing.size
  · unfold MapTime
    exact test.truthCases yes.listing.address no.listing.address
  · unfold MapTime
    exact test.truthCases yes.listing.switch no.listing.switch
  · intro b
    unfold MapTime
    exact test.truthCases (yes.listing.label b) (no.listing.label b)
  · unfold MatrixTime MapTime
    exact test.truthCases yes.listing.plane no.listing.plane
  · unfold TestTime
    exact test.truthCases yes.listing.cells no.listing.cells
  · intro J B _ y a n g C hg env circ
    unfold MapTime
    refine (env.trans (test.reindex a)).truthCases ?_ ?_
    · exact yes.program {j // p (a j)} (fun j => ⟨a j.val,j.property⟩) (fun j => C j.val)
        (fun j => hg j.val) (env.reindex Subtype.val) (circ.reindex Subtype.val)
    · exact no.program {j // ¬p (a j)} (fun j => ⟨a j.val,j.property⟩) (fun j => C j.val)
        (fun j => hg j.val) (env.reindex Subtype.val) (circ.reindex Subtype.val)
  · intro J B _ y a b v env prog data
    refine (env.trans (test.reindex a)).truthCases ?_ ?_
    · exact yes.encode {j // p (a j)} (fun j => ⟨a j.val,j.property⟩) (fun j => b j.val) (fun j => v j.val)
        (env.reindex Subtype.val) (WordTime.reindex prog Subtype.val)
        (WordTime.reindex data Subtype.val)
    · exact no.encode {j // ¬p (a j)} (fun j => ⟨a j.val,j.property⟩) (fun j => b j.val) (fun j => v j.val)
        (env.reindex Subtype.val) (WordTime.reindex prog Subtype.val)
        (WordTime.reindex data Subtype.val)
  · intro J B _ y a b V env tape
    unfold TestTime
    refine (env.trans (test.reindex a)).truthCases ?_ ?_
    · exact yes.decode {j // p (a j)} (fun j => ⟨a j.val,j.property⟩) (fun j => b j.val) (fun j => V j.val)
        (env.reindex Subtype.val) (tape.reindex Subtype.val)
    · exact no.decode {j // ¬p (a j)} (fun j => ⟨a j.val,j.property⟩) (fun j => b j.val) (fun j => V j.val)
        (env.reindex Subtype.val) (tape.reindex Subtype.val)

#print axioms TraceOrder.cases

end Andreev.Bit
