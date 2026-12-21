import ReadableTable

namespace Andreev.Network

open Andreev.Projection

/-- Transport a readable table along a field isomorphism, preserving the cap and readout. -/
theorem ReadableTable.transport {K L : Type} [Field K] [Field L] {k n : ℕ}
    {P : (Fin n → Bool) → Prop} (t : ReadableTable K k P) (e : K ≃+* L) :
    Nonempty (ReadableTable L k P) := by
  let matrix (x y : L) := t.matrix (e.symm x) (e.symm y)
  let address := t.address.trans e.toEquiv.toEmbedding
  let symbols (i : Fin n) (b : Bool) := (t.symbols i b).map e.toEquiv.toEmbedding
  let polys : BoundedPolynomial L k ≃ BoundedPolynomial K k :=
    (Polynomial.mapEquiv e.symm).toEquiv.subtypeEquiv (fun f => by
      change f.natDegree ≤ k ↔ (f.map e.symm.toRingHom).natDegree ≤ k
      rw [Polynomial.natDegree_map_eq_of_injective e.symm.injective])
  have eval_polys (f : BoundedPolynomial L k) (x : L) :
      (polys f).val.eval (e.symm x) = e.symm (f.val.eval x) := by
    change (f.val.map e.symm.toRingHom).eval (e.symm.toRingHom x) =
      e.symm.toRingHom (f.val.eval x)
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  let fitting : {f : BoundedPolynomial L k // ∀ x, matrix x (f.val.eval x) = true} ≃
      {f : BoundedPolynomial K k // ∀ x, t.matrix x (f.val.eval x) = true} :=
    polys.subtypeEquiv (fun f => e.symm.toEquiv.forall_congr (by
      intro x
      change t.matrix (e.symm x) (e.symm (f.val.eval x)) = true ↔
        t.matrix (e.symm x) ((polys f).val.eval (e.symm x)) = true
      rw [eval_polys]))
  have address_symm (i : Fin n) : e.symm (address i) = t.address i :=
    e.symm_apply_apply _
  have mem_symbols (i : Fin n) (b : Bool) (y : L) :
      y ∈ symbols i b ↔ e.symm y ∈ t.symbols i b := Finset.mem_map_equiv
  refine ⟨⟨matrix, address, symbols, ?_, ?_, fitting.trans t.equiv, ?_⟩⟩
  · intro i y
    simpa only [matrix, address_symm, mem_symbols] using t.partition i (e.symm y)
  · intro i
    exact (Finset.disjoint_map _).mpr (t.disjoint i)
  · intro f i
    rw [mem_symbols, ← eval_polys, address_symm]
    exact t.reads (fitting f) i

#print axioms ReadableTable.transport

end Andreev.Network
