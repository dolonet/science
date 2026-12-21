import PaperMenuTime

namespace Andreev.Bit.PaperGraph

open Andreev.Network Andreev.Projection Andreev.Bit.PaperMenu
open DG285.Membership.FieldInput

variable {I : Type} {s : I → Request} {r : ∀ i, (s i).Table}

/-- A coloring gives the actual coefficients, including all trailing zeros. -/
theorem Timed.encodes (h : Timed s r) (cap : ∀ i, (s i).k < (s i).q) :
    WordTime (fun a : Input s => wordPair (s a.1.1).word ((s a.1.1).colors a.2.val))
      (fun a => let P := (r a.1.1).forTests a.1.2 a.2
                coeffs (s a.1.1).number P.val P.property.1) := by
  let j (a : Input s) := a.1.1
  let p (a : Input s) : BoundedPolynomial (AdjoinRoot (s (j a)).f) (s (j a)).k :=
    let P := (r a.1.1).forTests a.1.2 a.2
    ⟨P.val,P.property.1⟩
  have x := WordTime.self (fun a : Input s =>
    wordPair (s a.1.1).word ((s a.1.1).colors a.2.val))
  have env := x.left
  letI : ∀ a : Input s, Fintype (AdjoinRoot (s (j a)).f) :=
    fun a => residueFintype (s (j a)).f (s (j a)).monic
  have field := (Request.fieldTime s).pull j env
  have deg := env.trans ((Request.capTime s).reindex j)
  refine (field.values_iff (P := p) deg ?_).mp ?_
  · intro a
    rw [card_residue (s (j a)).f (s (j a)).monic]
    exact cap (j a)
  · exact h.forward _ j (fun a => GraphTable.allColors a.2) env x.right

/-- Starting with the coefficients of *any* fit, recover its entire
coloring. No auxiliary row data or inverse matrix is supplied. -/
theorem Timed.decodes (h : Timed s r) (cap : ∀ i, (s i).k < (s i).q) :
    WordTime (fun a : Output s r => wordPair (s a.1.1).word
      (coeffs (s a.1.1).number a.2.val a.2.property.1))
      (fun a => (s a.1.1).colors (((r a.1.1).forTests a.1.2).symm a.2).val) := by
  let j (a : Output s r) := a.1.1
  let p (a : Output s r) : BoundedPolynomial (AdjoinRoot (s (j a)).f) (s (j a)).k :=
    ⟨a.2.val,a.2.property.1⟩
  have x := WordTime.self (fun a : Output s r =>
    wordPair (s a.1.1).word (coeffs (s a.1.1).number a.2.val a.2.property.1))
  have env := x.left
  letI : ∀ a : Output s r, Fintype (AdjoinRoot (s (j a)).f) :=
    fun a => residueFintype (s (j a)).f (s (j a)).monic
  have field := (Request.fieldTime s).pull j env
  have deg := env.trans ((Request.capTime s).reindex j)
  have small (a : Output s r) : (s (j a)).k < Fintype.card (AdjoinRoot (s (j a)).f) := by
    rw [card_residue (s (j a)).f (s (j a)).monic]
    exact cap (j a)
  have vals := (field.values_iff (P := p) deg small).mpr x.right
  exact (h.extra j env).valuesToPass ((Request.graphTime s).pull j env)
    field.size (fun a => a.1.2) (fun a => a.2) vals

#print axioms Timed.encodes
#print axioms Timed.decodes

end Andreev.Bit.PaperGraph
