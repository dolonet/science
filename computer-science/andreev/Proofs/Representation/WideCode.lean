import WideReadout

namespace Andreev.Bit

open Polynomial Andreev.Trace

variable {K T : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype T] [Nonempty T]
  {p h k D u : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  {y : T → K} {ℓ : K →ₗ[ZMod p] (Fin u → ZMod p)}
  {U : Submodule (ZMod p) (T → Fin u → ZMod p)}
  {b : WideData y ℓ U}

/-- The exact code before and after multiplication by the padding polynomial. -/
theorem WideStored.readout (d : WideStored b)
    (η : K →ₗ[ZMod p] (Fin u → ZMod p)) (he : ∀ a, η (a ^ p - a) = ℓ a)
    (hq : Fintype.card K = p ^ h) (hh : 2 ≤ h)
    (hc : d.C.natDegree ≤ p ^ ((h-1)/2)) (hD : D+1 = (p-1)*d.C.natDegree)
    (V Z : Finset K) (rows : ∀ t, y t ∈ V) (disjoint : Disjoint V Z) (cap : k = Z.card + D)
    (test : ∀ P : K[X], P.natDegree ≤ D →
      (Pass p h d.C (d.M * P) ↔ ∀ a ∈ V, P.eval a ∈ linearAllowed p h d.C d.M a)) :
    ∃ (r : WideTable y U k) (P : ↥U → K[X]),
      r.marked = paddedRow V Z (linearAllowed p h d.C d.M) ∧
      (∀ t a, r.read t a = η (a / (rootProduct Z).eval (y t) / d.M.eval (y t) ^ (p-1))) ∧
      (∀ a, d.M * P a = delta p d.C (store d.B (b.expand.symm a))) ∧
      ∀ a, (r.encode a).val = rootProduct Z * P a := by
  letI : Nonempty (Fin b.n) := ⟨⟨0,b.pos⟩⟩
  obtain ⟨e,eq⟩ := d.valid.code_equiv Fintype.card_pos hq hh hc hD
  obtain ⟨pad,back,value⟩ := exact_linear_padding d.C d.M y V Z rows disjoint cap test
  let code := b.expand.symm.trans e
  let read (t : T) (a : K) := η (a / (rootProduct Z).eval (y t) / d.M.eval (y t) ^ (p-1))
  refine ⟨⟨_,read,code.trans pad,?_⟩,fun a => (code a).val,rfl,fun _ _ => rfl,
    fun a => eq (b.expand.symm a),fun a => value (code a)⟩
  intro a t
  obtain ⟨c,rfl⟩ := b.expand.surjective a
  simp only [code, read, Equiv.trans_apply, Equiv.symm_apply_apply, back]
  rw [read_storage y b.Q b.W d.B d.M d.C d.agree (fun t => d.regular (y t))
    (fun j t => d.ratio j (y t)) η ℓ he c _ (eq c) t, b.formula, Finset.sum_apply]
  rfl

#print axioms WideStored.readout

end Andreev.Bit
