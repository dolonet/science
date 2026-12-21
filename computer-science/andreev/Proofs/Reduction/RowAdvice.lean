import TwoPlacements
import PlacementPull

namespace Andreev.Bit

noncomputable def rowMask {K : Type} (z : Numbering K) (U : Finset K) : List Bool :=
  List.ofFn (fun j => truthBit (z.elem j ∈ U))

noncomputable def withRows {A K : Type} (x : List A) (z : Numbering K) (U : Finset K) :
    List (A ⊕ Bool) :=
  wordPair x (rowMask z U)

theorem withRows_length {A K : Type} [Fintype K] (x : List A) (z : Numbering K)
    (U : Finset K) : (withRows x z U).length = x.length + Fintype.card K := by
  simpa only [withRows, wordPair_length, rowMask, List.length_ofFn, Fintype.card_fin] using
    congrArg (x.length + ·) (Fintype.card_congr z.elem)

theorem withRows_time {I : Type*} {A : Type} [Fintype A] {K : I → Type}
    [∀ i, DecidableEq (K i)] [∀ i, Fintype (K i)] {x : I → List A}
    {z : ∀ i, Numbering (K i)} (U : ∀ i, Finset (K i)) (size : SizeTime x z) :
    let w := fun i => withRows (x i) (z i) (U i)
    WordTime w x ∧ TestTime w z (fun i a => a ∈ U i) ∧ TestTime w z (fun i a => a ∈ (U i)ᶜ) := by
  dsimp only
  let mask := fun i => rowMask (z i) (U i)
  have readInput : WordTime (fun i => withRows (x i) (z i) (U i)) x :=
    WordTime.fst x mask
  have readRows : TestTime (fun i => withRows (x i) (z i) (U i)) z (fun i a => a ∈ U i) :=
    WordTime.snd x mask
  refine ⟨readInput, readRows, TestTime.build _ (readInput.trans size) ?_⟩
  intro J B _ y s a env ha
  simpa only [Finset.mem_compl] using ((readRows.pull s env).apply ha).truthNot

end Andreev.Bit

#print axioms Andreev.Bit.withRows_length
#print axioms Andreev.Bit.withRows_time
