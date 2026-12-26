import Grid.ComplexityGuard

/-!
# Section 7.3. Certificate length and the patch case

The cardinal bound uses *all* assignments. Certificates are indexed by
exactly their number of rules. No padding assumption is needed.
-/
namespace Grid.Complexity
variable {n m k : ℕ} {mode : Mode}

noncomputable def ones (f : FunctionOn n) : ℕ := by
  classical
  exact Fintype.card {x // f x}

theorem ones_bound (f : FunctionOn n) : ones f ≤ 2^n := by
  classical
  rw [← table_card]
  exact Fintype.card_subtype_le f

theorem list_accepted (mode : Mode) (f : FunctionOn (n+1)) :
    Dictionary mode f (ones f) := by
  classical
  let e := Fintype.equivFin {x // f x}
  refine ⟨_,le_refl _,fun i => exactRule mode (e.symm i).val,?_⟩
  intro x
  simp only [exactRule_iff]
  constructor
  · intro hx
    refine ⟨e ⟨x,hx⟩,?_⟩
    rw [e.symm_apply_apply]
  · rintro ⟨i,rfl⟩
    exact (e.symm i).property

theorem dictionary_mono {f : FunctionOn n} {a b : ℕ} (h : Dictionary mode f a)
    (hab : a ≤ b) : Dictionary mode f b := by
  obtain ⟨r,hr,hp⟩ := h
  exact ⟨r,hr.trans hab,hp⟩

theorem certificate_cap (mode : Mode) (f : FunctionOn (n+1)) (k : ℕ) :
    Dictionary mode f k ↔ Dictionary mode f (min k (2^(n+1))) := by
  constructor
  · intro h
    rcases le_total k (2^(n+1)) with ha | ha
    · rwa [min_eq_left ha]
    · rw [min_eq_right ha]
      exact dictionary_mono (list_accepted mode f) (ones_bound f)
  · exact fun h => dictionary_mono h (min_le_left _ _)

/-- The admission mask of a model with unbounded offset indices is actually
supported on the input row. -/
theorem Rule.outside (p : Rule n mode) {j : ℕ} (h : n ≤ j) :
    p.pattern j = none := by
  obtain ⟨s,hs⟩ := p.hasStart
  by_contra hn
  have hh := p.valid s hs j hn
  omega

noncomputable def Rule.encode (p : Rule n mode) : Term n × Image n := by
  classical
  exact (fun i => p.pattern i.val, fun i => decide (p.starts i.val))

theorem Rule.encode_injective : Function.Injective (encode (n:=n) (mode:=mode)) := by
  classical
  intro p q he
  have hpat : p.pattern = q.pattern := by
    funext j
    by_cases hj : j < n
    · exact congrFun (congrArg Prod.fst he) ⟨j,hj⟩
    · rw [p.outside (le_of_not_gt hj), q.outside (le_of_not_gt hj)]
  have hs : p.starts = q.starts := by
    funext j
    by_cases hj : j < n
    · have h := congrFun (congrArg Prod.snd he) ⟨j,hj⟩
      simpa [encode] using h
    · apply propext
      exact ⟨fun h => (hj (p.start_bound h)).elim,fun h => (hj (q.start_bound h)).elim⟩
  cases p
  cases q
  simp only at hpat hs
  subst_vars
  rfl

theorem ones_guarded (f : FunctionOn m) :
    ones (guarded f) = ones f := by
  classical
  let g : {x // f x} → {y // guarded f y} := fun x =>
    ⟨surround true x.val,by simpa [guarded,bothEnds] using x.property⟩
  let g' : {y // guarded f y} → {x // f x} :=
    fun y => ⟨inside y.val,y.property.2⟩
  have e : Function.LeftInverse g' g := fun x => Subtype.ext (inside_surround true x.val)
  have e' : Function.LeftInverse g g' := by
    intro y
    apply Subtype.ext
    funext i
    change surround true (inside y.val) i = y.val i
    exact allCells (P:=fun j => surround true (inside y.val) j = y.val j)
      (by simp [y.property.1.1])
      (by simp [y.property.1.2])
      (fun j => by simp [surround,inside]) i
  exact Fintype.card_congr (Equiv.mk g' g e' e)

theorem Rule.patch_singleton (p : Rule (m+2) .I)
    (h : ∀ x, p.accepts x → bothEnds x) {x y : Image (m+2)}
    (hx : p.accepts x) (hy : p.accepts y) : x = y := by
  obtain ⟨s,hs,hsx⟩ := hx
  obtain ⟨t,ht,hty⟩ := hy
  have hs0 := p.guard_start h hs
  have ht0 := p.guard_start h ht
  subst s t
  have hlast : p.pattern (m+1) = some true := by
    simpa [Rule.term,Fin.last] using (p.endpoints h hs).2
  funext i
  have hc : p.pattern i.val ≠ none := p.dense rfl _ _
    (Nat.le_of_lt_succ i.isLt) (by simp [hlast])
  cases he : p.term 0 i with
  | none => exact (hc (by simpa [Rule.term] using he)).elim
  | some b => exact (hsx i _ he).trans (hty i _ he).symm

theorem proposition17_patch (f : FunctionOn m) (k : ℕ) :
    Dictionary .I (guarded f) k ↔ ones f ≤ k := by
  classical
  rw [← ones_guarded]
  constructor
  · rintro ⟨r,hr,p,hp⟩
    have assignments : ∀ x : {x // guarded f x}, ∃ j, (p j).accepts x.val :=
      fun x => (hp x.val).mp x.property
    choose g hg using assignments
    have hi : Function.Injective g := by
      intro x y he
      apply Subtype.ext
      apply (p (g y)).patch_singleton (fun z hz => ((hp z).mpr ⟨g y,hz⟩).1)
      · rw [← he]
        exact hg x
      · exact hg y
    have hcard := Fintype.card_le_of_injective g hi
    rw [Fintype.card_fin] at hcard
    exact hcard.trans hr
  · exact dictionary_mono (list_accepted .I _)

end Grid.Complexity

