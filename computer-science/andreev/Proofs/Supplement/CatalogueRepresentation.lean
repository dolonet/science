import CatalogueLists
import CatalogueSplit

namespace Andreev.Cost.Catalogue

open DG285.ProgramCost Andreev.Projection DG29.NW

variable {K : Type} [Field K] {s b k B : ℕ} (t : Catalogue K k s b B)

private def joinInputs :
    (Σ u : Input b, {x : Input s // t.pred u x}) ≃ {a // t.openPred a} where
  toFun p := ⟨Sum.elim p.1 p.2.val,p.2.property⟩
  invFun a := ⟨fun j => a.val (.inl j),fun i => a.val (.inr i),a.property⟩
  left_inv _ := rfl
  right_inv a := by
    apply Subtype.ext
    funext j
    cases j <;> rfl

theorem joint_fits :
    ∃ e : {f // t.openTable.Contains f} ≃ {a // t.openPred a},
      ∀ f i, f.val.val.eval (t.jointAddress i) ∈ t.jointLists.symbols i ((e f).val i) := by
  obtain ⟨e,he⟩ := t.split_open
  let d := Equiv.sigmaCongrRight (fun u => (t.read u).equiv)
  refine ⟨e.trans (d.trans t.joinInputs),?_⟩
  intro f i
  have eq := congrArg Subtype.val (he f)
  rw [← eq]
  cases i with
  | inl j =>
    rw [t.joint_switch]
    exact (t.control (e f).1 j _).mp ((e f).2.property (t.switch j))
  | inr i =>
    rw [t.joint_data (e f).1, t.joint_address_data (e f).1]
    exact (t.read (e f).1).reads (e f).2 i

noncomputable def jointRep :
    Representation K K (BoundedPolynomial K k) (Fin b ⊕ Fin s) Bool :=
  LabeledLists.toRepresentation (table := t.openTable) t.jointLists t.openPred
    (Classical.choose t.joint_fits) (Classical.choose_spec t.joint_fits)

theorem joint_value (f : BoundedPolynomial K k) (z : K) :
    t.jointRep.value f z = f.val.eval z := rfl

theorem joint_pred (u : Input b) (x : Input s) :
    t.jointRep.accepts (Sum.elim u x) = t.pred u x := rfl

#print axioms joint_fits
#print axioms joint_value
#print axioms joint_pred

end Andreev.Cost.Catalogue
