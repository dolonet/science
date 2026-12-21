import Tours

namespace Andreev.Cuts

variable {V : Type} [Fintype V] [DecidableEq V]

theorem target_mem (I : Finset V) (σ τ : Equiv.Perm V)
    (fixed : ∀ x, x ∉ I → σ x = τ x) (x : V) (hx : x ∈ I) :
    σ x ∈ I.map τ.toEmbedding := by
  let y := τ.symm (σ x)
  have hy : τ y = σ x := τ.apply_symm_apply (σ x)
  have hyI : y ∈ I := by
    by_contra hout
    have hyx : y = x := σ.injective ((fixed y hout).trans hy)
    exact hout (hyx.symm ▸ hx)
  exact Finset.mem_map.mpr ⟨y, hyI, hy⟩

theorem target_eq (I : Finset V) (σ τ : Equiv.Perm V)
    (fixed : ∀ x, x ∉ I → σ x = τ x) :
    I.map σ.toEmbedding = I.map τ.toEmbedding := by
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact target_mem I σ τ fixed x hx
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact target_mem I τ σ (fun z hz => (fixed z hz).symm) x hx

end Andreev.Cuts

#print axioms Andreev.Cuts.target_mem
#print axioms Andreev.Cuts.target_eq
