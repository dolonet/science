import ShiftOrbit

namespace Andreev.Direct

open Function

/-- A permutation whose forward orbit from `a` visits every vertex has a cyclic order. -/
theorem orbit_order {V : Type} [Fintype V] (f : Equiv.Perm V) (a : V)
    (all : ∀ x, Visits f a x) : DG285.HCProjection.CyclicOrder f a := by
  classical
  let visit (i : ℕ) := (f : V → V)^[i] a
  let initial (i : Fin (Fintype.card V)) := visit i.val
  have hsurj : Surjective initial := by
    intro x
    let n := Nat.find (all x)
    have hvisit : visit n = x := Nat.find_spec (all x)
    -- A repeated visit before reaching `x` would shorten its first visit.
    have hshorten (i j : ℕ) (hij : i < j) (hj : j ≤ n) (heq : visit i = visit j) :
        False := by
      have h := congrArg (fun y => (f : V → V)^[n - j] y) heq
      change _^[n - j] (_^[i] a) = _^[n - j] (_^[j] a) at h
      rw [← iterate_add_apply, ← iterate_add_apply, Nat.sub_add_cancel hj] at h
      exact Nat.find_min (all x) (show n - j + i < n by omega) (h.trans hvisit)
    have hprefix : Injective (fun i : Fin (n + 1) => visit i.val) := by
      intro i j heq
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact (hshorten _ _ h (by omega) heq).elim
      · exact h
      · exact (hshorten _ _ h (by omega) heq.symm).elim
    have hcard := Fintype.card_le_of_injective _ hprefix
    rw [Fintype.card_fin] at hcard
    exact ⟨⟨n, by omega⟩, hvisit⟩
  have hbij : Bijective initial :=
    (Fintype.bijective_iff_surjective_and_card initial).mpr ⟨hsurj, Fintype.card_fin _⟩
  refine ⟨⟨Equiv.ofBijective initial hbij, fun _ => rfl⟩, ?_⟩
  change visit (Fintype.card V) = a
  -- If the visit at the cardinality matched a positive index,
  -- its two predecessors would repeat within the initial segment.
  obtain ⟨i, hi⟩ := hsurj (visit (Fintype.card V))
  change visit i.val = visit (Fintype.card V) at hi
  cases hidx : i.val with
  | zero =>
    rw [hidx] at hi
    exact hi.symm
  | succ k =>
    have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt i.isLt
    have hcard : Fintype.card V = Fintype.card V - 1 + 1 := by omega
    rw [hidx, hcard] at hi
    have hstep (t : ℕ) : visit (t + 1) = f (visit t) :=
      iterate_succ_apply' _ _ _
    rw [hstep, hstep] at hi
    have heq : initial ⟨k, by omega⟩ = initial ⟨Fintype.card V - 1, by omega⟩ :=
      f.injective hi
    have hk : k = Fintype.card V - 1 := congrArg Fin.val (hbij.1 heq)
    omega

#print axioms Andreev.Direct.orbit_order

end Andreev.Direct
