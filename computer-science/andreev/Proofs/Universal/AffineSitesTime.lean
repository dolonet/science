import AffineFamily
import ReflectionList
import RoutePredicate
import SymbolNumber

namespace Andreev.Bit

open Andreev.Two.Affine

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F X U : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (F i)]
  {f : ∀ i, Numbering (F i)} {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (U i)}
  {ξ : ∀ i, F i} {u : ∀ i, X i ↪ F i} {a : ∀ i, U i ↪ X i}

theorem FieldTime.mark (h : FieldTime x f) (xs : SizeTime x e)
    (hu : MapTime x e f (fun i b => u i b)) (hz : ValueTime x f ξ)
    {v : ∀ i, X i} (hv : ValueTime x e v) :
    ValueTime x (fun _ => Numbering.bool) (fun i => Andreev.Two.Affine.mark (u i) (ξ i) (v i)) := by
  have inv := h.div h.one (hu.apply h.size hv)
  have test : TestTime x e (fun i b => 1 / u i (v i) = u i b ∨
      1 / u i (v i) = ξ i * u i b) := by
    refine TestTime.build _ xs ?_
    intro J B _ y s b env arg
    have fld := h.pull s env
    have cand := (hu.pull s env).apply fld.size arg
    have lhs := inv.pull s env
    exact (lhs.eq cand).truthOr (lhs.eq (fld.mul (hz.pull s env) cand))
  refine ((test.any xs).toValue Numbering.bool).congr (fun _ => rfl) ?_
  intro i
  have eqMark : truthBit (∃ b, 1 / u i (v i) = u i b ∨
      1 / u i (v i) = ξ i * u i b) = Andreev.Two.Affine.mark (u i) (ξ i) (v i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [truthBit_iff, Andreev.Two.Affine.mark, decide_eq_true_eq]
  dsimp only
  rw [eqMark]

private theorem fieldTimeMiddle (h : FieldTime x f) (xs : SizeTime x e)
    (hu : MapTime x e f (fun i b => u i b)) (hz : ValueTime x f ξ)
    {v : ∀ i, X i} (hv : ValueTime x e v) :
    ValueTime x f (fun i => mu (u i) (ξ i) (v i) / u i (v i)) := by
  have mark := h.mark xs hu hz hv
  have m := ValueTime.cond mark.toSymbol (h.mul hz hz) h.one
  refine (h.div m (hu.apply h.size hv)).congr (fun _ => rfl) ?_
  intro i
  dsimp only
  rw [← marked]
  simp only [multiplier, pow_two]

theorem FieldTime.allSites (h : FieldTime x f) (xs : SizeTime x e) (us : SizeTime x z)
    (hu : MapTime x e f (fun i b => u i b)) (ha : MapTime x z e (fun i b => a i b))
    (hz : ValueTime x f ξ) (nz : ∀ i, ξ i ≠ 0) (sep : ∀ i, Separate (u i) (ξ i)) :
    MapTime x (fun i => (e i).sum ((z i).sum (z i))) (fun i => (f i).option)
      (fun i b => Andreev.Two.Affine.allSites (u i) (a i) (ξ i) (nz i) (sep i) b) := by
  refine MapTime.build _ (xs.sum (us.sum us)) h.size.option ?_
  intro J B _ y s p env arg
  apply ValueTime.sumCases (xs.pull s env) arg
  · intro hp
    let r := fun j : (j : J) × {b : X (s j) // p j = Sum.inl b} => j.1
    have fld := h.pull (s ∘ r) (env.reindex r)
    have original := (hu.pull (s ∘ r) (env.reindex r)).apply fld.size hp
    refine original.some.congr (fun _ => rfl) ?_
    intro j
    dsimp only [Function.comp_apply, r]
    simp only [j.2.property]
    rfl
  · intro hp
    let R := (j : J) × {b : U (s j) ⊕ U (s j) // p j = Sum.inr b}
    let r := fun j : R => j.1
    apply ValueTime.sumCases (us.pull (s ∘ r) (env.reindex r)) hp
    · intro hv
      let L := (j : R) × {b : U (s (r j)) // j.2.val = Sum.inl b}
      let q := fun j : L => s (r j.1)
      have env' := env.reindex (fun j : L => r j.1)
      have fld := h.pull q env'
      have sz := xs.pull q env'
      have input := (ha.pull q env').apply sz hv
      have out := fieldTimeMiddle fld sz (hu.pull q env') (hz.pull q env') input
      refine out.some.congr (fun _ => rfl) ?_
      intro j
      dsimp only [q, r]
      simp only [j.1.2.property, j.2.property]
      rfl
    · intro hv
      let L := (j : R) × {b : U (s (r j)) // j.2.val = Sum.inr b}
      let q := fun j : L => s (r j.1)
      have env' := env.reindex (fun j : L => r j.1)
      have fld := h.pull q env'
      have input := (ha.pull q env').apply (xs.pull q env') hv
      have out := fld.mul (hz.pull q env') ((hu.pull q env').apply fld.size input)
      refine out.some.congr (fun _ => rfl) ?_
      intro j
      dsimp only [q, r]
      simp only [j.1.2.property, j.2.property]
      rfl

end Andreev.Bit

#print axioms Andreev.Bit.FieldTime.mark
#print axioms Andreev.Bit.FieldTime.allSites
