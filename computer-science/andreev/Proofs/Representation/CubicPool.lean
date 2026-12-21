import FullCubicSpan

namespace Andreev.Bit

open Polynomial Andreev.CubicFiber

variable {E T Y Z : Type} [Field E]

abbrev Params (a : E) := {u : E // Irreducible (Q a u)}

abbrev Pool (a b : E) := Params a ⊕ Params b

noncomputable def poolNum (z : Numbering E) (a b : E) : Numbering (Pool a b) :=
  (z.subtype (fun t => Irreducible (Q a t))).sum (z.subtype (fun t => Irreducible (Q b t)))

noncomputable def cubicPool (a b : E) : Pool a b → E[X] :=
  Sum.elim (fun t => Q a t.val) (fun t => Q b t.val)

theorem cubicPool_spec (a b : E) (j : Pool a b) :
    Irreducible (cubicPool a b j) ∧ (cubicPool a b j).degree = 3 := by
  cases j with
  | inl t => exact ⟨t.property,degree_Q _ _⟩
  | inr t => exact ⟨t.property,degree_Q _ _⟩

noncomputable def rawColumn {C : Type} (P : C → E[X]) (χ : Eˣ →* Multiplicative (ZMod 3))
    (y : T → E) (c : C) (t : T) : ZMod 3 :=
  charValue χ ((P c).eval (y t))

/-- Keep each parameter on each side as a separate index before testing independence. -/
theorem pool_span [Fintype E] [Fintype Y] [Fintype Z] {y : T → E}
    (l : SideData (I := Y) y) (r : SideData (I := Z) y)
    (divides : 3 ∣ Fintype.card E - 1) (χ : Eˣ →* Multiplicative (ZMod 3))
    (kernel : CubicKernel χ) :
    Submodule.span (ZMod 3) (Set.range (rawColumn (cubicPool l.a r.a) χ y)) =
      LinearMap.range (pull l.i) ⊔ LinearMap.range (pull r.i) := by
  let f (a : E) (j : Params a) (t : T) := charValue χ ((Q a j.val).eval (y t))
  have eq : rawColumn (cubicPool l.a r.a) χ y = Sum.elim (f l.a) (f r.a) := by
    funext j
    cases j <;> rfl
  rw [eq, Set.Sum.elim_range, Submodule.span_union]
  exact congrArg₂ (· ⊔ ·) (fullCubicSpan l divides χ kernel) (fullCubicSpan r divides χ kernel)

#print axioms Params
#print axioms Pool
#print axioms poolNum
#print axioms cubicPool
#print axioms cubicPool_spec
#print axioms rawColumn
#print axioms pool_span

end Andreev.Bit
