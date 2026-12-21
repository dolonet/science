import AllFields
import RawCircuit

namespace Andreev.Network

open Andreev.Projection

/-- A Boolean table and local readout. The domain of the equivalence contains
every fitting polynomial, including zero whenever it fits. -/
structure ReadableTable (K : Type) [Field K] (k : ℕ) {n : ℕ}
    (accepts : (Fin n → Bool) → Prop) where
  matrix : K → K → Bool
  address : Fin n ↪ K
  symbols : Fin n → Bool → Finset K
  partition : ∀ i y, matrix (address i) y = true ↔ y ∈ symbols i false ∨ y ∈ symbols i true
  disjoint : ∀ i, Disjoint (symbols i false) (symbols i true)
  equiv : {f : BoundedPolynomial K k // ∀ x, matrix x (f.val.eval x) = true} ≃
    {b // accepts b}
  reads : ∀ f i, f.val.val.eval (address i) ∈ symbols i ((equiv f).val i)

/-- The existence and readout assertions of Theorem 1 for a prescribed field. -/
theorem prescribed_field {s n m k : ℕ} (hs : 2 ≤ s) (c : RawCircuit n m) (hm : m ≤ s)
    (K : Type) [Field K] [Fintype K]
    (h : (48504000000 : ℝ) * s * Real.logb 2 (Fintype.card K) ≤
      min (k : ℝ) (Real.sqrt (Fintype.card K))) (hu : k ≤ Fintype.card K / 3) :
    Nonempty (ReadableTable K k c.accepted) := by
  classical
  obtain ⟨t,ht,d,hd⟩ := c.pad hs hm
  obtain ⟨w⟩ := all_fields hs d ht K h hu
  let M := fun x y => decide (w.marked x y)
  let a : {f : BoundedPolynomial K k // ∀ x, M x (f.val.eval x) = true} ≃
      {f : BoundedPolynomial K k // ∀ x, w.marked x (f.val.eval x)} :=
    Equiv.subtypeEquiv (Equiv.refl _) (by intro f; simp [M])
  let b : {b // DG285.Grid.accepted d b} ≃ {b // c.accepted b} :=
    Equiv.subtypeEquiv (Equiv.refl _) hd
  refine ⟨⟨M,w.address,w.lists.symbols,?_,w.lists.disjoint,a.trans (w.equiv.trans b),?_⟩⟩
  · intro i y
    simpa [M] using w.lists.partition i y
  · exact fun f i => w.reads (a f) i

#print axioms prescribed_field

end Andreev.Network
