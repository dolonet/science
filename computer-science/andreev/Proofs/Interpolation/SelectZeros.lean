import TakeSubset

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {z : ∀ i, Numbering (K i)} {k n : I → ℕ} {T : ∀ i, Finset (K i)}

/-- Select exactly enough zero rows to raise a positive coefficient count to the new cap. -/
theorem TestTime.selectZeros (keep : TestTime x z (fun i a => a ∈ T i)) (sz : SizeTime x z)
    (cap : WordTime x (fun i => marks (k i))) (ns : WordTime x (fun i => marks (n i)))
    (le : ∀ i, n i ≤ k i + 1)
    (room : ∀ i, (T i).card + (k i + 1) ≤ Fintype.card (K i) + n i) :
    ∃ Z : ∀ i, Finset (K i), TestTime x z (fun i a => a ∈ Z i) ∧
      (∀ i, Disjoint (T i) (Z i)) ∧ ∀ i, (Z i).card + n i = k i + 1 := by
  have rest : TestTime x z (fun i a => a ∈ (T i)ᶜ) := by
    refine TestTime.build _ sz ?_
    intro J B _ w s a env ha
    simpa only [Finset.mem_compl] using ((keep.pull s env).apply ha).truthNot
  have enough (i : I) : k i + 1 - n i ≤ ((T i)ᶜ).card := by
    rw [Finset.card_compl]
    have := room i
    omega
  obtain ⟨Z,hz,sub,card⟩ :=
    rest.takeSubset sz ((cap.add (WordTime.fixed x (marks 1))).sub ns) enough
  refine ⟨Z,hz,?_,?_⟩
  · intro i
    exact Finset.disjoint_left.mpr fun _ ht ha => Finset.mem_compl.mp (sub i ha) ht
  · intro i
    rw [card,Nat.sub_add_cancel (le i)]

#print axioms TestTime.selectZeros

end Andreev.Bit
