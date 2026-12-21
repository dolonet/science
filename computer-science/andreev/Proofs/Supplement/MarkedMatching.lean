import MarkedIso

namespace Andreev.Marked

/-- A common node map and common images of the cycle bonds determine the matching. -/
theorem matching_inj {r : ℕ} {hr : 0 < r} {σ σ' τ : Equiv.Perm (Fin r)}
    (f : Renaming hr σ τ) (g : Renaming hr σ' τ)
    (he : f.node = g.node) (hb : ∀ i, f.bond (.inl i) = g.bond (.inl i)) :
    σ = σ' := by
  apply Equiv.ext
  intro j
  have preimage :
      ∃ k : Fin r, f.bond (.inr j) = g.bond (.inr k) := by
    obtain ⟨e, h⟩ := g.bond.surjective (f.bond (.inr j))
    cases e with
    | inl i =>
      have bad : Sum.inl i = Sum.inr j := f.bond.injective ((hb i).trans h)
      cases bad
    | inr k => exact ⟨k, h.symm⟩
  obtain ⟨k, hk⟩ := preimage
  have hf := f.ends (.inr j)
  have hg := g.ends (.inr k)
  rw [he, hk] at hf
  simp only [cycleGraph_src_inr, cycleGraph_dst_inr] at hf hg
  have finish (hlo : lo j = lo k) (hhi : hi (σ j) = hi (σ' k)) :
      σ j = σ' j := by
    have hjk : j = k := lo_injective hlo
    subst k
    exact hi_injective hhi
  rcases hf with ⟨hfs, hfd⟩ | ⟨hfs, hfd⟩ <;>
    rcases hg with ⟨hgs, hgd⟩ | ⟨hgs, hgd⟩
  · exact finish (g.node.injective (hfs.trans hgs.symm))
      (g.node.injective (hfd.trans hgd.symm))
  · exact (lo_ne_hi j (σ' k) (g.node.injective (hfs.trans hgd.symm))).elim
  · exact (lo_ne_hi j (σ' k) (g.node.injective (hfs.trans hgd.symm))).elim
  · exact finish (g.node.injective (hfs.trans hgs.symm))
      (g.node.injective (hfd.trans hgd.symm))

end Andreev.Marked

#print axioms Andreev.Marked.matching_inj
