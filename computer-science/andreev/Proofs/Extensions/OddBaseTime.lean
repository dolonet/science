import ImageNumber
import InheritField
import WordCompare
import WordFirst

namespace Andreev.OddPack

open Andreev.Bit Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {k : ∀ i, Numbering (K i)}

/-- Number the base field by the image ranks of the Frobenius fixed points. -/
theorem number_base (h : FieldTime x k) (q : ∀ i, SquareField (F i) (K i))
    (size : WordTime x (fun i => marks (Fintype.card (F i)))) :
    ∃ f : ∀ i, Numbering (F i), QuadraticTime x f k q := by
  have test : TestTime x k (fun i y => ∃ v, algebraMap (F i) (K i) v = y) := by
    refine TestTime.build _ h.size ?_
    intro J B _ y r v env arg
    have res := ((h.pull r env).pow arg (env.trans (size.reindex r))).eq arg
    simpa only [← SquareField.fixed (q _), SquareField.frob] using res
  obtain ⟨f, fs, emb⟩ :=
    test.numberImage h.size (fun i => (algebraMap (F i) (K i)).injective)
  exact ⟨f, h.quadratic fs emb q⟩

/-- Recover the base size from the extension size by a bounded unary search. -/
theorem automatic_base (h : FieldTime x k) (q : ∀ i, SquareField (F i) (K i)) :
    ∃ f : ∀ i, Numbering (F i), QuadraticTime x f k q := by
  let n (i : I) := Fintype.card (K i)
  have ext : WordTime x (fun i => marks (n i)) := by
    refine h.size.congr (fun _ => rfl) ?_
    intro i
    rw [show (k i).size = n i from by simpa [n] using Fintype.card_congr (k i).elem]
  have cardSquare (i : I) : n i = Fintype.card (F i) * Fintype.card (F i) :=
    (q i).card.trans (pow_two _)
  let a (i : I) : Fin (n i + 1) :=
    ⟨Fintype.card (F i), Nat.lt_succ_of_le
      ((Nat.le_mul_self _).trans (cardSquare i).ge)⟩
  let test (i : I) (j : Fin (n i + 1)) := decide (j.val * j.val = n i)
  refine number_base h q (WordTime.firstFin test
    (ext.add (WordTime.fixed x (marks 1))) ?_ a ?_)
  · let J := (i : I) × Fin (n i + 1)
    let env (j : J) := x j.1
    let idx (j : J) := marks j.2.val
    have pos := WordTime.snd env idx
    refine ((pos.mul pos).listEq ((WordTime.fst env idx).trans
      (ext.reindex Sigma.fst))).congr (fun _ => rfl) ?_
    intro j
    have eq : marks (j.2.val * j.2.val) = marks (n j.1) ↔
        j.2.val * j.2.val = n j.1 :=
      ⟨fun h => by simpa only [marks_length] using congrArg List.length h,
        congrArg marks⟩
    simp only [test, eq]
  · intro i
    apply firstFin_iff.mpr
    constructor
    · simp [test, a, cardSquare]
    · intro j hj
      have lt : j.val < Fintype.card (F i) := hj
      have square : j.val * j.val < n i := calc
        j.val * j.val ≤ j.val * Fintype.card (F i) := Nat.mul_le_mul_left _ lt.le
        _ < Fintype.card (F i) * Fintype.card (F i) :=
          Nat.mul_lt_mul_of_pos_right lt (Nat.zero_lt_of_lt lt)
        _ = n i := (cardSquare i).symm
      simp [test, square.ne]

end Andreev.OddPack

#print axioms Andreev.OddPack.number_base
#print axioms Andreev.OddPack.automatic_base
