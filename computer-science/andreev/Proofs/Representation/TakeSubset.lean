import ChooseFactors
import PaddedTests
import OrbitTables
import FilterTime
import CandidateCode

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Fintype (K i)] {z : ∀ i, Numbering (K i)}
  {S : ∀ i, Finset (K i)} {m : I → ℕ}

/-- Take the first m members of each set in its inherited numbering. -/
theorem TestTime.takeSubset (h : TestTime x z (fun i a => a ∈ S i))
    (size : SizeTime x z) (count : WordTime x (fun i => marks (m i)))
    (room : ∀ i, m i ≤ (S i).card) :
    ∃ Z : ∀ i, Finset (K i), TestTime x z (fun i a => a ∈ Z i) ∧
      (∀ i, Z i ⊆ S i) ∧ ∀ i, (Z i).card = m i := by
  classical
  let selected (i : I) := (z i).subtype (fun a => a ∈ S i)
  have capacity (i : I) : m i ≤ (selected i).size := by
    simpa only [Numbering.size_card, Fintype.card_coe] using room i
  let initial (i : I) : Fin (m i) ↪ ↥(S i) :=
    (Fin.castLEEmb (capacity i)).trans (selected i).elem.toEmbedding
  let entry (i : I) : Fin (m i) ↪ K i :=
    (initial i).trans (Function.Embedding.subtype (fun a => a ∈ S i))
  let Z (i : I) := Finset.univ.map (entry i)
  have member (i : I) (a : K i) : a ∈ Z i ↔ ∃ j, entry i j = a := by
    simp [Z]
  refine ⟨Z, ?_, ?_, fun i => by simp [Z]⟩
  · have prefixSize : SizeTime x (fun i => Numbering.fin (m i)) := count
    refine TestTime.build _ size ?_
    intro J B _ y s a env arg
    have n := prefixSize.pull s env
    have equalEntry : TestTime y (fun j => Numbering.fin (m (s j)))
        (fun j d => entry (s j) d = a j) := by
      refine TestTime.build _ n ?_
      intro L C _ w t d localEnv idx
      have rank : ValueTime w (fun l => selected (s (t l)))
          (fun l => initial (s (t l)) (d l)) := by
        simpa [ValueTime, initial, Numbering.rank, Numbering.fin] using idx
      have value := ((h.pull s env).pull t localEnv).subtypeVal
        ((size.pull s env).pull t localEnv) rank
      exact value.eq (arg.pull t localEnv)
    simpa only [member] using equalEntry.any n
  · intro i a ha
    obtain ⟨j, rfl⟩ := (member i a).mp ha
    exact (initial i j).property

#print axioms TestTime.takeSubset

end Andreev.Bit
