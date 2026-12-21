import TableCompleteness

namespace Andreev.Network.ReadableTable

open Andreev.Projection

variable {K : Type} [Field K] {k b s : ℕ}
    {accepts : (Fin (b + s) → Bool) → Prop}
    (w : ReadableTable K k accepts) (u : Fin b → Bool)

private noncomputable def programmedMatrix (x y : K) : Bool := by
  classical
  exact decide (w.matrix x y = true ∧
    ∀ j : Fin b, x = w.address (Fin.castAdd s j) →
      y ∈ w.symbols (Fin.castAdd s j) (u j))

private theorem programmedMatrix_iff (x y : K) :
    programmedMatrix w u x y = true ↔
      w.matrix x y = true ∧
        ∀ j : Fin b, x = w.address (Fin.castAdd s j) →
          y ∈ w.symbols (Fin.castAdd s j) (u j) := by
  simp [programmedMatrix]

private theorem data_ne_switch (i : Fin s) (j : Fin b) :
    w.address (Fin.natAdd b i) ≠ w.address (Fin.castAdd s j) := by
  intro h
  have hval := congrArg Fin.val (w.address.injective h)
  change b + i.val = j.val at hval
  exact (not_le_of_gt j.isLt) (hval ▸ Nat.le_add_right b i.val)

private abbrev Fits (matrix : K → K → Bool) (k : ℕ) :=
  {f : BoundedPolynomial K k // ∀ x, matrix x (f.val.eval x) = true}

private def originalFit (f : Fits (programmedMatrix w u) k) : Fits w.matrix k :=
  ⟨f.val, fun x => ((programmedMatrix_iff w u x _).mp (f.property x)).1⟩

private theorem read_label_unique (f : Fits w.matrix k) (i : Fin (b + s)) (v : Bool)
    (h : f.val.val.eval (w.address i) ∈ w.symbols i v) :
    (w.equiv f).val i = v := by
  have hr := w.reads f i
  have hd := Finset.disjoint_left.mp (w.disjoint i)
  cases he : (w.equiv f).val i <;> rw [he] at hr <;> cases v
  · rfl
  · exact (hd hr h).elim
  · exact (hd h hr).elim
  · rfl

private theorem append_suffix (f : Fits (programmedMatrix w u) k) :
    Fin.append u (fun i => (w.equiv (originalFit w u f)).val (Fin.natAdd b i)) =
      (w.equiv (originalFit w u f)).val := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact (read_label_unique w (originalFit w u f) (Fin.castAdd s j) (u j)
      (((programmedMatrix_iff w u _ _).mp (f.property _)).2 j rfl)).symm
  · rw [Fin.append_right]

private def programmedEquiv :
    Fits (programmedMatrix w u) k ≃ {a : Fin s → Bool // accepts (Fin.append u a)} where
  toFun f :=
    ⟨fun i => (w.equiv (originalFit w u f)).val (Fin.natAdd b i),
      (append_suffix w u f).symm ▸ (w.equiv (originalFit w u f)).property⟩
  invFun a := by
    let f := w.equiv.symm ⟨Fin.append u a.val, a.property⟩
    refine ⟨f.val, fun x => (programmedMatrix_iff w u x _).mpr ⟨f.property x, ?_⟩⟩
    intro j hx
    subst x
    have hr := w.reads f (Fin.castAdd s j)
    simpa [f] using hr
  left_inv f := by
    apply Subtype.ext
    have h : (⟨Fin.append u (fun i => (w.equiv (originalFit w u f)).val (Fin.natAdd b i)),
        (append_suffix w u f).symm ▸ (w.equiv (originalFit w u f)).property⟩ :
        {a : Fin (b + s) → Bool // accepts a}) = w.equiv (originalFit w u f) :=
      Subtype.ext (append_suffix w u f)
    change (w.equiv.symm _).val = f.val
    rw [h, Equiv.symm_apply_apply]
    rfl
  right_inv a := by
    apply Subtype.ext
    funext i
    change (w.equiv (w.equiv.symm ⟨Fin.append u a.val, a.property⟩)).val (Fin.natAdd b i) =
      a.val i
    rw [Equiv.apply_symm_apply]
    exact Fin.append_right u a.val i

/-- Open only the selected list at each switch row and keep the suffix rows for
data readout. -/
noncomputable def programmed :
    ReadableTable K k (fun a => accepts (Fin.append u a)) where
  matrix := programmedMatrix w u
  address := (Fin.natAddEmb b).trans w.address
  symbols i := w.symbols (Fin.natAdd b i)
  partition i y := by
    change programmedMatrix w u (w.address (Fin.natAdd b i)) y = true ↔ _
    rw [programmedMatrix_iff]
    exact ⟨fun h => (w.partition _ _).mp h.1,
      fun h => ⟨(w.partition _ _).mpr h, fun j hj => (data_ne_switch w i j hj).elim⟩⟩
  disjoint i := w.disjoint (Fin.natAdd b i)
  equiv := programmedEquiv w u
  reads f i := w.reads (originalFit w u f) (Fin.natAdd b i)

theorem programmed_matrix (x y : K) :
    (w.programmed u).matrix x y = true ↔
      w.matrix x y = true ∧
        ∀ j : Fin b, x = w.address (Fin.castAdd s j) →
          y ∈ w.symbols (Fin.castAdd s j) (u j) :=
  programmedMatrix_iff w u x y

@[simp] theorem programmed_address (i : Fin s) :
    (w.programmed u).address i = w.address (Fin.natAdd b i) :=
  rfl

@[simp] theorem programmed_symbols (i : Fin s) (v : Bool) :
    (w.programmed u).symbols i v = w.symbols (Fin.natAdd b i) v :=
  rfl

theorem programmed_equiv_symm_val
    (a : {a : Fin s → Bool // accepts (Fin.append u a)}) :
    ((w.programmed u).equiv.symm a).val =
      (w.equiv.symm ⟨Fin.append u a.val, a.property⟩).val :=
  rfl

theorem programmed_equiv_apply_val
    (f : {f : BoundedPolynomial K k //
      ∀ x, (w.programmed u).matrix x (f.val.eval x) = true}) :
    ((w.programmed u).equiv f).val = fun i =>
      (w.equiv ⟨f.val, fun x => ((w.programmed_matrix u x _).mp (f.property x)).1⟩).val
        (Fin.natAdd b i) :=
  rfl

#print axioms programmed
#print axioms programmed_matrix
#print axioms programmed_address
#print axioms programmed_symbols
#print axioms programmed_equiv_symm_val
#print axioms programmed_equiv_apply_val

end Andreev.Network.ReadableTable
