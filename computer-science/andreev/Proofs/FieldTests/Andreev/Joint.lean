import Andreev.Projection

/-!
# All programs in one projection

The representation is for the table with both menus exposed. Its accepting
predicate takes the switch bits and the data bits on disjoint sets of rows.
-/

open scoped BigOperators Classical

namespace Andreev.Projection

variable {Row Col Word Switch Data R : Type*}

/-- Exposing disjoint menus gives the disjoint union of the programmed tables.
`fixed` tests the other rows and `atSwitch` gives the column at each switch. -/
noncomputable def exposedMenusEquiv (fixed : Word → Prop) (atSwitch : Word → Switch → Col)
    (menu : Switch → Bool → Col → Prop)
    (disjoint : ∀ j c, ¬ (menu j false c ∧ menu j true c)) :
    {w // fixed w ∧ ∀ j, ∃ b, menu j b (atSwitch w j)} ≃
      Σ u : Switch → Bool, {w // fixed w ∧ ∀ j, menu j (u j) (atSwitch w j)} where
  toFun w := ⟨fun j => Classical.choose (w.property.2 j), w.val, w.property.1,
    fun j => Classical.choose_spec (w.property.2 j)⟩
  invFun p := ⟨p.2.val, p.2.property.1, fun j => ⟨p.1 j, p.2.property.2 j⟩⟩
  left_inv _ := rfl
  right_inv := by
    have unique (j : Switch) (c : Col) (b b' : Bool)
        (h : menu j b c) (h' : menu j b' c) : b = b' := by
      cases b <;> cases b'
      · rfl
      · exact (disjoint j c ⟨h, h'⟩).elim
      · exact (disjoint j c ⟨h', h⟩).elim
      · rfl
    rintro ⟨u, w, hw, hu⟩
    have e (j) : ∃ b, menu j b (atSwitch w j) := ⟨u j, hu j⟩
    have he : (fun j => Classical.choose (e j)) = u :=
      funext fun j => unique j _ _ _ (Classical.choose_spec (e j)) (hu j)
    exact Sigma.ext he (by cases he; rfl)

namespace Representation

variable (rep : Representation Row Col Word (Switch ⊕ Data) Bool)

/-- Split a joint accepting assignment into a program and a witness for it. -/
def splitAccepted :
    {a // rep.accepts a} ≃
      Σ u : Switch → Bool, {x : Data → Bool // rep.accepts (Sum.elim u x)} where
  toFun a := ⟨a.val ∘ Sum.inl, a.val ∘ Sum.inr, by
    have h : Sum.elim (a.val ∘ Sum.inl) (a.val ∘ Sum.inr) = a.val := by
      funext i
      cases i <;> rfl
    exact h.symm ▸ a.property⟩
  invFun p := ⟨Sum.elim p.1 p.2.val, p.2.property⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    cases i <;> rfl
  right_inv _ := rfl

variable [Fintype Row] [Fintype Word] [Fintype Switch] [Fintype Data] [CommSemiring R]

/-- Joint graph sum over an arbitrary commutative semiring. -/
theorem joint_projection (P : Switch → Bool → R) (Y : Data → Bool → R) :
    rep.toTable.graphSum (rep.cellWeight (Sum.elim P Y)) =
      ∑ u : Switch → Bool, (∏ j, P j (u j)) *
        ∑ x : {x : Data → Bool // rep.accepts (Sum.elim u x)}, ∏ i, Y i (x.val i) := by
  rw [rep.projection_identity]
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.univ_sigma_univ]
  apply Fintype.sum_equiv rep.splitAccepted
  intro a
  exact Fintype.prod_sum_type _

/-- Keeping exactly one menu per switch selects the requested program. -/
theorem select_program (v : Switch → Bool) (Y : Data → Bool → R) :
    rep.toTable.graphSum
      (rep.cellWeight (Sum.elim (fun j b => if b = v j then 1 else 0) Y)) =
      ∑ x : {x : Data → Bool // rep.accepts (Sum.elim v x)}, ∏ i, Y i (x.val i) := by
  rw [rep.joint_projection, Finset.sum_eq_single v]
  · simp
  · intro u _ h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    apply mul_eq_zero_of_left _
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  · simp

#print axioms joint_projection
#print axioms select_program

end Representation

/-- The same substitution on the full polynomial, with evaluation as the
word map. The coefficient map and both weight families are arbitrary. -/
theorem nisanWigderson_joint {E S : Type*} [CommSemiring E] [Fintype E]
    [CommSemiring R] [CommSemiring S] [Fintype Switch] [Fintype Data] {k : ℕ}
    (rep : Representation E E (BoundedPolynomial E k) (Switch ⊕ Data) Bool)
    (hasEval : ∀ p a, rep.value p a = p.val.eval a)
    (coeffMap : R →+* S) (P : Switch → Bool → S) (Y : Data → Bool → S) :
    MvPolynomial.eval₂Hom coeffMap
      (fun cell => rep.cellWeight (Sum.elim P Y) cell.1 cell.2) (nisanWigderson E R k) =
      ∑ u : Switch → Bool, (∏ j, P j (u j)) *
        ∑ x : {x : Data → Bool // rep.accepts (Sum.elim u x)}, ∏ i, Y i (x.val i) := by
  letI := boundedPolynomialFintype (E := E) k
  simpa only [nisanWigderson, map_sum, map_prod, MvPolynomial.eval₂Hom_X',
    Table.graphSum, Table.wordWeight, hasEval] using rep.joint_projection P Y

#print axioms exposedMenusEquiv
#print axioms nisanWigderson_joint

end Andreev.Projection
