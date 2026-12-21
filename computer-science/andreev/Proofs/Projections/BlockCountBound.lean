import CountFibers
import CountLog
import BlockAgreement

namespace Andreev.Cuts

variable {K : Type} [Field K] [Fintype K] {k n : ℕ}

theorem block_bounds (hn : 0 < n) (b : Fin (6*n) → Fin 7 → Fin (6*n))
    (first : ∀ i, b i 0 = i)
    (room : ∀ I : Finset (Fin (6*n)), I.card = 3*n → 4*n ≤ (covers b I).card)
    (hk : k < Fintype.card K) (proj : PositiveImage K k (words ℝ (blockWord b))) :
    2^(6*n) ≤ Fintype.card K ^ (k+1) ∧
      2^(6*n) ≤ Fintype.card K ^ (Fintype.card K-k) * 2^(4*n) := by
  classical
  have inj := block_injective b first
  constructor
  · obtain ⟨u,_,eq⟩ := proj
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      graph_limit _ inj u eq
  · obtain ⟨cuts⟩ := word_cuts _ inj proj (3*n) (by omega) (by rw [Fintype.card_fin]; omega)
    rw [← record_count K hk]
    apply count_fibers cuts.tag n (Fintype.card_fin _)
    intro a
    refine ⟨_, shared_indices (Fintype.card_fin _) b room (cuts.part a) (cuts.size a), ?_⟩
    exact fun y same => block_agree b _ cuts a y same

/-- The block system is fixed before the field and the projection are chosen. -/
theorem hard_blocks (n : ℕ) (hn : 0 < n) :
    ∃ b : Fin (6*n) → Fin 7 → Fin (6*n), (∀ i, b i 0 = i) ∧
      ∀ (K : Type) [Field K] [Fintype K] (k : ℕ), k < Fintype.card K →
        PositiveImage K k (words ℝ (blockWord b)) →
          2*(n : ℝ) ≤ min ((k : ℝ)+1) ((Fintype.card K-k : ℕ) : ℝ) *
            Real.logb 2 (Fintype.card K) := by
  obtain ⟨b,first,room⟩ := overlap_cover n hn
  refine ⟨b,first,?_⟩
  intro K _ _ k hk proj
  obtain ⟨left,right⟩ := block_bounds hn b first room hk proj
  exact count_log n _ k Fintype.one_lt_card left right

#print axioms block_bounds
#print axioms hard_blocks

end Andreev.Cuts
