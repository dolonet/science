import ReadableTable
import Andreev.Padding

namespace Andreev.Raise

open Polynomial Finset Andreev.Network Andreev.Projection

variable {F K : Type} [Field F] [Field K] [Fintype F] (e : F →+* K)

def kept : Finset K := univ.map (⟨e,e.injective⟩ : F ↪ K)

def source (S : F → Set F) (z : K) : Set K :=
  {y | ∃ x : F, e x = z ∧ ∃ v ∈ S x, e v = y}

theorem mem_kept (x : F) : e x ∈ kept e :=
  mem_map.mpr ⟨x,mem_univ _,rfl⟩

theorem mem_source (S : F → Set F) (x : F) (y : K) :
    y ∈ source e S (e x) ↔ ∃ v ∈ S x, e v = y := by
  constructor
  · rintro ⟨z,h,hz⟩
    rwa [e.injective h] at hz
  · exact fun h => ⟨x,rfl,h⟩

theorem eval_source (S : F → Set F) (f : F[X]) :
    (∀ z ∈ kept e, (f.map e).eval z ∈ source e S z) ↔ ∀ x, f.eval x ∈ S x := by
  have eq (x : F) : (f.map e).eval (e x) ∈ source e S (e x) ↔ f.eval x ∈ S x := by
    rw [mem_source, eval_map, eval₂_at_apply]
    simp only [e.injective.eq_iff, exists_eq_right]
  constructor
  · exact fun h x => (eq x).mp (h _ (mem_kept e x))
  · intro h z hz
    obtain ⟨x,_,rfl⟩ := mem_map.mp hz
    exact (eq x).mpr (h x)

#print axioms kept
#print axioms source
#print axioms mem_kept
#print axioms mem_source
#print axioms eval_source

end Andreev.Raise
