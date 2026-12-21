import CatalogueOpen

namespace Andreev.Cost.Catalogue

open DG285.ProgramCost Andreev.Projection

/-- Each polynomial in the exposed table passes at exactly one setting. -/
theorem split_open {K : Type} [Field K] {s b k B : ℕ} (t : Catalogue K k s b B) :
    ∃ e : {f // t.openTable.Contains f} ≃ (Σ u : Input b, t.Pass u),
      ∀ f, (e f).2.val = f.val := by
  classical
  let setting (f : {f // t.openTable.Contains f}) : Input b :=
    fun j => (Classical.choose (f.property (t.switch j))) j
  have passes (f : {f // t.openTable.Contains f}) : ∀ z,
      (t.read (setting f)).matrix z (f.val.val.eval z) = true := by
    intro z
    by_cases h : ∃ j, t.switch j = z
    · obtain ⟨j, rfl⟩ := h
      exact (t.control (setting f) j _).mpr
        ((t.control (Classical.choose (f.property (t.switch j))) j _).mp
          (Classical.choose_spec (f.property (t.switch j))))
    · obtain ⟨u, hu⟩ := f.property z
      rw [t.fixed (setting f) u z (fun j hj => h ⟨j, hj⟩)]
      exact hu
  let forget (p : Σ u : Input b, t.Pass u) : {f // t.openTable.Contains f} :=
    ⟨p.2.val, fun z => ⟨p.1, p.2.property z⟩⟩
  refine ⟨{
    toFun := fun f => ⟨setting f, f.val, passes f⟩
    invFun := forget
    left_inv := fun _ => rfl
    right_inv := ?_
  }, fun _ => rfl⟩
  intro p
  have h : setting (forget p) = p.1 := by
    funext j
    have hSetting : p.2.val.val.eval (t.switch j) ∈ t.lists j (setting (forget p) j) :=
      (t.control (setting (forget p)) j _).mp
        (passes (forget p) (t.switch j))
    have hProgram := (t.control p.1 j _).mp (p.2.property (t.switch j))
    cases hs : setting (forget p) j <;> cases hp : p.1 j
    · rfl
    · rw [hs] at hSetting
      rw [hp] at hProgram
      exact False.elim (Finset.disjoint_left.mp (t.disjoint j) hSetting hProgram)
    · rw [hs] at hSetting
      rw [hp] at hProgram
      exact False.elim (Finset.disjoint_left.mp (t.disjoint j) hProgram hSetting)
    · rfl
  have samePolynomial {u v : Input b} (huv : u = v) (f : t.Pass u) (g : t.Pass v)
      (hfg : f.val = g.val) : HEq f g := by
    subst v
    exact heq_of_eq (Subtype.ext hfg)
  exact Sigma.ext h (samePolynomial h _ _ rfl)

end Andreev.Cost.Catalogue

#print axioms Andreev.Cost.Catalogue.split_open
