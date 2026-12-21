import SelectZeros

namespace Andreev.Bit

/-- Retain all required rows while leaving exactly the prescribed number of zero rows. -/
theorem TestTime.padRows {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {z : ∀ i, Numbering (K i)} {T : ∀ i, Finset (K i)} {k D : I → ℕ}
    (keep : TestTime x z (fun i a => a ∈ T i)) (sz : SizeTime x z)
    (cap : WordTime x (fun i => marks (k i))) (degree : WordTime x (fun i => marks (D i)))
    (le : ∀ i, D i ≤ k i) (space : ∀ i, (T i).card + k i ≤ Fintype.card (K i)) :
    ∃ U : ∀ i, Finset (K i), TestTime x z (fun i a => a ∈ U i) ∧
      TestTime x z (fun i a => a ∈ (U i)ᶜ) ∧ (∀ i, T i ⊆ U i) ∧
      ∀ i, k i = (U i)ᶜ.card + D i := by
  have count : WordTime x (fun i => marks (D i + 1)) :=
    degree.add (WordTime.fixed x (marks 1))
  have room (i : I) : (T i).card + (k i + 1) ≤ Fintype.card (K i) + (D i + 1) := by
    have := space i
    omega
  obtain ⟨Z, test, disjoint, card⟩ :=
    keep.selectZeros sz cap count (fun i => Nat.succ_le_succ (le i)) room
  refine ⟨fun i => (Z i)ᶜ, ?_, ?_, ?_, ?_⟩
  · refine TestTime.build _ sz ?_
    intro J B _ w s a env ha
    simpa only [Finset.mem_compl] using ((test.pull s env).apply ha).truthNot
  · simpa only [compl_compl] using test
  · intro i a ha
    exact Finset.mem_compl.mpr (fun hz => Finset.disjoint_left.mp (disjoint i) ha hz)
  · intro i
    rw [compl_compl]
    have := card i
    omega

#print axioms Andreev.Bit.TestTime.padRows

end Andreev.Bit
