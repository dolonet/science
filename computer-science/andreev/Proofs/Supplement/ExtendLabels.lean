import ReadableTable
import Andreev.Padding

namespace Andreev.Raise

open Andreev.Network Finset

/-- Transport each reading list along the scaled field embedding at its address. -/
theorem labels {F K : Type} [Field F] [Field K] [Fintype F] [DecidableEq K]
    (e : F →+* K) {n k : ℕ} {a : (Fin n → Bool) → Prop} (t : ReadableTable F k a) (Z : Finset K)
    (nz : ∀ x : F, (rootProduct Z).eval (e x) ≠ 0) :
    ∃ L : Fin n → Bool → Finset K, (∀ i b, (L i b).card = (t.symbols i b).card) ∧
      (∀ i, Disjoint (L i false) (L i true)) ∧
      (∀ i b y, y ∈ L i b ↔ ∃ z ∈ t.symbols i b, (rootProduct Z).eval (e (t.address i)) * e z = y) := by
  let scale (i : Fin n) : F ↪ K :=
    ⟨fun z => (rootProduct Z).eval (e (t.address i)) * e z,
      fun _ _ h => e.injective (mul_left_cancel₀ (nz (t.address i)) h)⟩
  exact ⟨fun i b => (t.symbols i b).map (scale i), fun i b => card_map (scale i),
    fun i => (disjoint_map (scale i)).mpr (t.disjoint i), fun _ _ _ => mem_map⟩

#print axioms Andreev.Raise.labels

end Andreev.Raise
