import ReadableTable
import SiteEquiv

namespace Andreev.OddPack

open Andreev.Network Andreev.Projection Andreev.Bit

theorem from_singleton {K : Type} [Field K] {n k : ℕ} {p : (Fin n → Bool) → Prop}
    (L : K → Set K) (a : Fin n ↪ K) (v : Fin n → Bool → K)
    (inj : ∀ i, Function.Injective (v i))
    (allowed : ∀ i y, y ∈ L (a i) ↔ ∃ b, y = v i b)
    (e : {f : BoundedPolynomial K k // ∀ r, f.val.eval r ∈ L r} ≃ {x // p x})
    (read : ∀ f i, f.val.val.eval (a i) = v i ((e f).val i)) :
    ∃ t : ReadableTable K k p,
      t.matrix = (fun r y => truthBit (y ∈ L r)) ∧ t.address = a ∧
      (∀ i b, t.symbols i b = {v i b}) ∧
      ∀ x, (t.equiv.symm x).val = (e.symm x).val := by
  classical
  let M := fun r y => truthBit (y ∈ L r)
  let convert :
      {f : BoundedPolynomial K k // ∀ r, M r (f.val.eval r) = true} ≃
      {f : BoundedPolynomial K k // ∀ r, f.val.eval r ∈ L r} :=
    Equiv.subtypeEquiv (Equiv.refl _) (by intro f; simp [M])
  let t : ReadableTable K k p :=
    { matrix := M
      address := a
      symbols := fun i b => {v i b}
      partition := by
        intro i y
        simpa [M, Bool.exists_bool] using allowed i y
      disjoint := by
        intro i
        exact Finset.disjoint_singleton.mpr (fun h => Bool.false_ne_true (inj i h))
      equiv := convert.trans e
      reads := by
        intro f i
        exact Finset.mem_singleton.mpr (read (convert f) i) }
  exact ⟨t, rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩

#print axioms Andreev.OddPack.from_singleton

end Andreev.OddPack
