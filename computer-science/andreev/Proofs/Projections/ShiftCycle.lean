import ShiftSwap
import OrbitJoin
import ShiftReach

namespace Andreev.Direct

/-- Among shift permutations maximize the set visited from a. Any missing
outgoing edge from this set would allow a swap with a different orbit. -/
theorem shift_cycle {d : ℕ} (a : Bits d) :
    ∃ f : Equiv.Perm (Bits d), (∀ x, Shift x (f x)) ∧ ∀ z, Visits f a z := by
  classical
  let S := Finset.univ.filter (fun f : Equiv.Perm (Bits d) => ∀ x, Shift x (f x))
  have mem (f : Equiv.Perm (Bits d)) : f ∈ S ↔ ∀ x, Shift x (f x) := by simp [S]
  obtain ⟨r,hr⟩ := shift_rotation d
  obtain ⟨f,hf,best⟩ := Finset.exists_max_image S (fun f => (visited f a).card)
    ⟨r,(mem r).mpr hr⟩
  have good := (mem f).mp hf
  refine ⟨f,good,shift_reach a (Visits f a) (visits_self f a) ?_⟩
  intro x z hx edge
  let y := f.symm z
  have eq : f y = z := f.apply_symm_apply z
  suffices h : Visits f a y by rw [← eq]; exact visits_next h
  by_contra hy
  let g := (Equiv.swap x y).trans f
  have hg : g ∈ S := (mem g).mpr (shift_swap f good x y (eq.symm ▸ edge))
  obtain ⟨inc,inside⟩ := orbit_join f a x y hx hy
  exact (not_lt_of_ge (best g hg)) (visited_lt hy inside inc)

#print axioms shift_cycle

end Andreev.Direct
