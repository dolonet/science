import SlicedWord

namespace Andreev.Cuts

open Andreev.Projection

/-- A decomposition of a word exponent partitions its indices. -/
theorem slice_parts {V L : Type} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] (x : V → L) (a b : V × L →₀ ℕ)
    (h : a + b = inputExponent x) :
    ∃ I : Finset V, I.card = volume a ∧ a = slice I x ∧ b = slice Iᶜ x := by
  let I := Finset.univ.filter (fun i => a (i, x i) = 1)
  have coordinates (i : V) (l : L) :
      a (i, l) = slice I x (i, l) ∧ b (i, l) = slice Iᶜ x (i, l) := by
    have coeff := congrArg (fun c : V × L →₀ ℕ => c (i, l)) h
    change a (i, l) + b (i, l) = inputExponent x (i, l) at coeff
    rw [inputExponent_apply] at coeff
    rw [slice_apply, slice_apply]
    by_cases hl : x i = l
    · subst l
      rw [if_pos (rfl : x i = x i)] at coeff
      have mem : i ∈ I ↔ a (i, x i) = 1 := by simp [I]
      simp only [Finset.mem_compl, and_true]
      by_cases ha : a (i, x i) = 1
      · have hi := mem.mpr ha
        rw [if_pos hi, if_neg (not_not_intro hi)]
        omega
      · have hi := fun hm : i ∈ I => ha (mem.mp hm)
        rw [if_neg hi, if_pos hi]
        omega
    · simp [hl] at coeff ⊢
      exact coeff
  have ha : a = slice I x := Finsupp.ext (fun p => (coordinates p.1 p.2).1)
  have hb : b = slice Iᶜ x := Finsupp.ext (fun p => (coordinates p.1 p.2).2)
  exact ⟨I, by rw [ha]; exact (volume_partial I x).symm, ha, hb⟩

#print axioms Andreev.Cuts.slice_parts

end Andreev.Cuts
