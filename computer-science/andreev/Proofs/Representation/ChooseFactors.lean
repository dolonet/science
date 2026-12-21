import FactorTime
import PackFactors

namespace Andreev.Bit

open Polynomial Andreev.CubicFiber

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {E T C Y Z : I → Type} [∀ i, Field (E i)] [∀ i, Fintype (T i)]
  {χ : ∀ i, (E i)ˣ →* Multiplicative (ZMod 3)}
  {y : ∀ i, T i → E i} {e : ∀ i, T i}
  {V : ∀ i, Submodule (ZMod 3) (T i → ZMod 3)}
  {z : ∀ i, Numbering (E i)} {t : ∀ i, Numbering (T i)}

theorem FieldTime.selectFactors [∀ i, Fintype (C i)] {c : ∀ i, Numbering (C i)}
    {P : ∀ i, C i → Polynomial (E i)}
    (field : FieldTime x z) (char : CharTime x z χ)
    (rows : SizeTime x t) (addr : MapTime x t z y) (anchor : ValueTime x t e)
    (cols : SizeTime x c) (values : MatrixTime x c z z (fun i j u => (P i j).eval u))
    (spec : ∀ i j, Irreducible (P i j) ∧ (P i j).degree = 3)
    (one : ∀ i, (1 : T i → ZMod 3) ∈ V i)
    (span : ∀ i, Submodule.span (ZMod 3) (Set.range (rawColumn (P i) (χ i) (y i))) = V i) :
    ∃ B : ∀ i, FactorBasis (y i) (e i) (V i) (χ i), FactorTime x z B := by
  have matrix := char.normalColumns (P := P) field rows cols values addr anchor
  obtain ⟨n,ix,count,index,ind,allCols⟩ :=
    matrix.selectColumns rows cols colorTimeField
  choose B same formula using fun i => packFactors (y i) (e i) (P i) (χ i) (V i)
    (spec i) (one i) (span i) (ix i) (ind i) (allCols i)
  exact ⟨B,FactorTime.ofSelected (P := P) field cols values (addr.apply field.size anchor)
    count index same formula⟩

/-- Select the actual factors for the two orbit systems, including their
normalization at the given anchor. All subsequent tables use this same basis. -/
theorem FieldTime.factors [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
    (field : FieldTime x z) (char : CharTime x z χ)
    (rows : SizeTime x t) (addr : MapTime x t z y) (anchor : ValueTime x t e)
    (l : ∀ i, SideData (I := Y i) (y i)) (r : ∀ i, SideData (I := Z i) (y i))
    (left : ValueTime x z (fun i => (l i).a)) (right : ValueTime x z (fun i => (r i).a))
    (divides : ∀ i, 3 ∣ Fintype.card (E i) - 1) (kernel : ∀ i, CubicKernel (χ i)) :
    ∃ B : ∀ i, FactorBasis (y i) (e i)
      (LinearMap.range (Andreev.CubicFiber.pull (l i).i) ⊔ LinearMap.range (Andreev.CubicFiber.pull (r i).i)) (χ i),
        FactorTime x z B := by
  let c (i : I) := poolNum (z i) (l i).a (r i).a
  letI : ∀ i, Fintype (Pool (l i).a (r i).a) :=
    fun i => Fintype.ofEquiv _ (c i).elem
  obtain ⟨cols,values⟩ := field.poolTime left right
  refine field.selectFactors (P := fun i => cubicPool (l i).a (r i).a) char rows addr anchor
    cols values (fun _ => cubicPool_spec _ _) ?_
    (fun i => pool_span (l i) (r i) (divides i) (χ i) (kernel i))
  exact fun _ => Submodule.mem_sup_left (LinearMap.mem_range.mpr ⟨1,rfl⟩)

#print axioms FieldTime.selectFactors
#print axioms FieldTime.factors

end Andreev.Bit
