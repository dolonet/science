import OrbitField
import ShortReturn
import ShortOrbitCount
import OrbitRoom

namespace Andreev.Subfield

open Function Finset Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  {r n : ℕ} (q : Extension F K r)

theorem Extension.fresh (pos : 1 ≤ n) (fit : r*n^2 ≤ Fintype.card F)
    (used : Finset K) (bound : used.card ≤ r*n^2-r)
    (p : K[X]) (nz : p ≠ 0) (deg : p.natDegree ≤ (Fintype.card F+1)*(n-1)) :
    ∃ z : K, q.Full z ∧ z ∉ used ∧ p.eval z ≠ 0 := by
  classical
  let P := Fintype.card F
  let bad := univ.filter (fun z : K => ∃ j : Fin (r/2), z^(P^(j.val+1)) = z)
  have hc : bad.card ≤ P^(r-1) := short_count (K := K) (P := P) (r := r) (Fintype.one_lt_card (α := F)) q.length
  have roots : p.roots.toFinset.card ≤ (P+1)*(n-1) :=
    (Multiset.toFinset_card_le _).trans ((card_roots' p).trans deg)
  have count : (bad ∪ p.roots.toFinset ∪ used).card < Fintype.card K := by
    rw [q.card]
    refine lt_of_le_of_lt (card_union_le _ _) ?_
    exact lt_of_le_of_lt (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hc roots)) bound) (orbit_room pos q.length fit)
  have diff : ¬ (univ : Finset K) ⊆ bad ∪ p.roots.toFinset ∪ used :=
    fun e => (not_le_of_gt count) (by simpa only [card_univ] using card_le_card e)
  obtain ⟨z,_,hz⟩ := Finset.not_subset.mp diff
  simp only [mem_union, not_or] at hz
  refine ⟨z,full_of_no_short q.σ z (q.cycle z) ?_,hz.2,?_⟩
  · intro j h
    rw [q.iter] at h
    exact hz.1.1 (mem_filter.mpr ⟨mem_univ _,j,h⟩)
  · intro h
    exact hz.1.2 (Multiset.mem_toFinset.mpr ((mem_roots nz).mpr h))

#print axioms Extension.fresh

end Andreev.Subfield
