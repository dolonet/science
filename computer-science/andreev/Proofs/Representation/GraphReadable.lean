import GraphTable
import GenerateColor
import AllValues
import BuildInput

namespace Andreev.Bit

open Andreev.Network Andreev.Projection Polynomial

/-- Convert a graph table to a Boolean matrix with labeled symbols at its data rows. -/
theorem GraphTable.readable {K : Type} [Field K] [Fintype K] {n m k : ℕ}
    {c : RawCircuit n m} (r : GraphTable (Native.graph c) K k) :
    ∃ w : ReadableTable K k c.accepted,
      w.address = r.address ∧
      (∀ x y, w.matrix x y = truthBit (y ∈ r.marked x)) ∧
      (∀ i b y, y ∈ w.symbols i b ↔ y ∈ r.marked (r.address i) ∧ r.read i y = b) ∧
      ∀ a, (forwardPoly w a).val = (r.encode ((Native.graphEquiv c).symm a)).val := by
  classical
  let matrix := fun x y => truthBit (y ∈ r.marked x)
  let symbols := fun i b => Finset.univ.filter fun y => y ∈ r.marked (r.address i) ∧ r.read i y = b
  have mem_symbols (i : Fin n) (b : Bool) (y : K) :
      y ∈ symbols i b ↔ y ∈ r.marked (r.address i) ∧ r.read i y = b := by
    simp [symbols]
  let pack : {P : K[X] // P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ r.marked z} ≃
      {P : BoundedPolynomial K k // ∀ z, matrix z (P.val.eval z) = true} :=
    { toFun := fun P => ⟨⟨P.val, P.property.1⟩, fun z => (truthBit_iff _).mpr (P.property.2 z)⟩
      invFun := fun P => ⟨P.val.val, P.val.property, fun z => (truthBit_iff _).mp (P.property z)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let encode := (Native.graphEquiv c).symm.trans (r.encode.trans pack)
  let w : ReadableTable K k c.accepted :=
    { matrix := matrix
      address := r.address
      symbols := symbols
      partition := by
        intro i y
        simp only [matrix, truthBit_iff, mem_symbols]
        cases r.read i y <;> simp
      disjoint := by
        intro i
        refine Finset.disjoint_left.mpr fun {y} hfalse htrue => ?_
        exact Bool.false_ne_true
          (((mem_symbols i false y).mp hfalse).2.symm.trans ((mem_symbols i true y).mp htrue).2)
      equiv := encode.symm
      reads := by
        intro P i
        let f := r.encode.symm (pack.symm P)
        have hP : r.encode f = pack.symm P := r.encode.apply_symm_apply _
        change P.val.val.eval (r.address i) ∈ symbols i ((Native.graphEquiv c f).val i)
        refine (mem_symbols _ _ _).mpr ⟨(truthBit_iff _).mp (P.property _), ?_⟩
        have hread := (r.reads f i).trans (Native.graph_read c f i)
        rw [hP] at hread
        exact hread }
  exact ⟨w, rfl, fun _ _ => rfl, mem_symbols, fun _ => rfl⟩

#print axioms GraphTable.readable

end Andreev.Bit
