import CharTime

namespace Andreev.Bit

open Multiplicative

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {E : I → Type} [∀ i, Field (E i)] {z : ∀ i, Numbering (E i)}
  {χ : ∀ i, (E i)ˣ →* Multiplicative (ZMod 3)} {b : I → ZMod 3}

private theorem choose_anchor (field : FieldTime x z) (time : CharTime x z χ)
    (label : ValueTime x (fun _ => colorNum) b) (hb : ∀ i, b i ≠ 0)
    {P : ∀ i, E i → Prop} (ht : TestTime x z P)
    (h : ∀ i, ∃ a : E i, a ≠ 0 ∧ charValue (χ i) a = b i ∧ P i a) :
    ∃ g : ∀ i, (E i)ˣ, ValueTime x z (fun i => (g i : E i)) ∧
      (∀ i, toAdd (χ i (g i)) = b i) ∧ (∀ i, g i ≠ (g i)⁻¹) ∧
      ∀ i, P i (g i) := by
  let ok (i : I) (a : E i) := a ≠ 0 ∧ charValue (χ i) a = b i ∧ P i a
  have check : TestTime x z ok := by
    refine TestTime.build _ field.size ?_
    intro J B _ w s a env ha
    have nonzero := (ha.eq (field.pull s env).zero).truthNot
    have eq := ((time.pull s env).apply ha).eq (label.pull s env)
    exact nonzero.truthAnd (eq.truthAnd ((ht.pull s env).apply ha))
  let a (i : I) := (z i).first (ok i) (h i)
  have spec (i : I) : ok i (a i) := (z i).first_spec _ _
  let g (i : I) := Units.mk0 (a i) (spec i).1
  have val (i : I) : toAdd (χ i (g i)) = b i :=
    (charValue_unit (χ i) (g i)).symm.trans (spec i).2.1
  exact ⟨g,check.first field.size h,val,fun i => anchor_ne_inv ((val i).trans_ne (hb i)),
    fun i => (spec i).2.2⟩

theorem CharTime.splitAnchor (time : CharTime x z χ) (field : FieldTime x z)
    (one : ∀ i, ∃ v, charValue (χ i) v = 1)
    (label : ValueTime x (fun _ => colorNum) b) (hb : ∀ i, b i ≠ 0) :
    ∃ g : ∀ i, (E i)ˣ, ValueTime x z (fun i => (g i : E i)) ∧
      (∀ i, toAdd (χ i (g i)) = b i) ∧ ∀ i, g i ≠ (g i)⁻¹ := by
  have test : TestTime x z (fun _ _ => True) := by
    refine TestTime.build _ field.size ?_
    intro J B _ w s a _ _
    exact WordTime.fixed w _
  obtain ⟨g,hg,val,ne,_⟩ := choose_anchor field time label hb test (fun i => by
    obtain ⟨_,hv⟩ := one i
    obtain ⟨a,hn,he⟩ := split_anchor_exists hv (b i) (hb i)
    exact ⟨a,hn,he,trivial⟩)
  exact ⟨g,hg,val,ne⟩

theorem CharTime.nonsplitAnchor [∀ i, Fintype (E i)] {q : I → ℕ}
    (time : CharTime x z χ) (field : FieldTime x z)
    (one : ∀ i, ∃ v, charValue (χ i) v = 1)
    (label : ValueTime x (fun _ => colorNum) b) (hb : ∀ i, b i ≠ 0)
    (order : WordTime x (fun i => marks (q i)))
    (square : ∀ i, Fintype.card (E i) = q i ^ 2) (rem : ∀ i, q i % 3 = 2) :
    ∃ g : ∀ i, (E i)ˣ, ValueTime x z (fun i => (g i : E i)) ∧
      (∀ i, toAdd (χ i (g i)) = b i) ∧ (∀ i, g i ≠ (g i)⁻¹) ∧
      ∀ i, g i ^ q i = (g i)⁻¹ := by
  have test : TestTime x z (fun i a => a ^ q i = a⁻¹) := by
    refine TestTime.build _ field.size ?_
    intro J B _ w s a env ha
    have f := field.pull s env
    exact (f.pow ha (env.trans (order.reindex s))).eq (f.inv ha)
  obtain ⟨g,hg,val,ne,pow⟩ := choose_anchor field time label hb test (fun i => by
    obtain ⟨_,hv⟩ := one i
    exact nonsplit_anchor_exists hv (b i) (hb i) (square i) (rem i))
  refine ⟨g,hg,val,ne,fun i => Units.ext ?_⟩
  simpa only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] using pow i

#print axioms CharTime.splitAnchor
#print axioms CharTime.nonsplitAnchor

end Andreev.Bit
