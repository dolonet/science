import GrowLoop

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

/-- After one step per possible region cell, the regions have the required crossings. -/
theorem growState_correct {V E D A X : Type} [DecidableEq V] [DecidableEq A]
    [Fintype V] [Fintype A] {H : Graph V E D} {s t : A → X}
    {R : V → Finset A} {M : E → Finset A}
    (ord : Numbering (E × A)) (h : Segments H s t R M) :
    let U := growState ord H s t M R (Fintype.card V * Fintype.card A)
    Regions s t U ∧ (∀ v i, i ∈ U v → i ∈ R v ∨ ∃ e, i ∈ M e) ∧
      ∀ e, ∃ i ∈ M e, Crosses H s t U e i := by
  classical
  let state := growState ord H s t M R
  let cells (U : V → Finset A) : Finset (V × A) :=
    Finset.univ.filter (fun c => c.2 ∈ U c.1)
  have mem_cells (U : V → Finset A) (c : V × A) :
      c ∈ cells U ↔ c.2 ∈ U c.1 := by
    simp [cells]
  have invariant (j : ℕ) :
      Segments H s t (state j) M ∧
      (∀ v i, i ∈ state j v → i ∈ R v ∨ ∃ e, i ∈ M e) ∧
      ((∃ p, CanGrow H s t (state j) M p) → j ≤ (cells (state j)).card) := by
    induction j with
    | zero =>
      exact ⟨h, fun _ _ hi => Or.inl hi, fun _ => Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨segments, allowed, count⟩ := ih
      change Segments H s t (growStep ord H s t M (state j)) M ∧
        (∀ v i, i ∈ growStep ord H s t M (state j) v → i ∈ R v ∨ ∃ e, i ∈ M e) ∧
        ((∃ p, CanGrow H s t (growStep ord H s t M (state j)) M p) →
          j + 1 ≤ (cells (growStep ord H s t M (state j))).card)
      by_cases hit : ∃ p, CanGrow H s t (state j) M p
      · let p := ord.first (CanGrow H s t (state j) M) hit
        have ok : CanGrow H s t (state j) M p := ord.first_spec _ hit
        unfold growStep
        rw [dif_pos hit]
        change Segments H s t (addEdge H (state j) p) M ∧
          (∀ v i, i ∈ addEdge H (state j) p v → i ∈ R v ∨ ∃ e, i ∈ M e) ∧
          ((∃ q, CanGrow H s t (addEdge H (state j) p) M q) →
            j + 1 ≤ (cells (addEdge H (state j) p)).card)
        refine ⟨segments.grow ok, ?_, ?_⟩
        · intro v i hi
          by_cases hv : v = H.src p.1
          · simp only [addEdge, if_pos hv, Finset.mem_insert] at hi
            rcases hi with rfl | hi
            · exact Or.inr ⟨p.1, ok.1⟩
            · exact allowed v i hi
          · exact allowed v i (by simpa [addEdge, hv] using hi)
        · intro _
          have sub : cells (state j) ⊆ cells (addEdge H (state j) p) := by
            intro c hc
            have hi := (mem_cells _ _).mp hc
            apply (mem_cells _ _).mpr
            by_cases hv : c.1 = H.src p.1
            · rw [addEdge, if_pos hv]
              exact Finset.mem_insert_of_mem hi
            · simpa [addEdge, hv] using hi
          have strict : cells (state j) ⊂ cells (addEdge H (state j) p) := by
            apply (Finset.ssubset_iff_of_subset sub).mpr
            refine ⟨(H.src p.1, p.2), ?_, fun hm => ok.2.1 ((mem_cells _ _).mp hm)⟩
            exact (mem_cells _ _).mpr (by simp [addEdge])
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (count hit) (Finset.card_lt_card strict))
      · unfold growStep
        rw [dif_neg hit]
        exact ⟨segments, allowed, fun impossible => (hit impossible).elim⟩
  let n := Fintype.card V * Fintype.card A
  obtain ⟨segments, allowed, count⟩ := invariant n
  have closed : ¬∃ p, CanGrow H s t (state n) M p := by
    intro hit
    have lower := count hit
    obtain ⟨p, hp⟩ := hit
    have hstrict : cells (state n) ⊂ (Finset.univ : Finset (V × A)) := by
      exact (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
        ⟨(H.src p.1, p.2), Finset.mem_univ _, fun hm => hp.2.1 ((mem_cells _ _).mp hm)⟩
    have hlt : (cells (state n)).card < n := by
      simpa [n, Fintype.card_prod] using Finset.card_lt_card hstrict
    exact (not_lt_of_ge lower) hlt
  exact ⟨segments.regions, allowed, segments.cross_of_closed closed⟩

#print axioms growState_correct

end Andreev.Bit
