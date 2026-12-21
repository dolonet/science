import GateAssignment
import GateRows

namespace Andreev.MatrixGate

open DG285.Grid Matrix

variable {F : Type} [Field F] {n s : ℕ} (c : Circuit n s) (u : F)

def assign (x : {x // accepted c x}) : {d // Pass c u d} :=
  ⟨vector F (eval c x.val),from_eval c u _ x.property⟩

theorem input_value (x : Fin n → Bool) (i : Fin n) : eval c x (c.input i) = x i := by
  rw [eval,c.input_node]
  rfl

theorem assign_bijective (good : Good u) : Function.Bijective (assign c u) := by
  constructor
  · intro x y he
    apply Subtype.ext
    funext i
    have eq := congrArg (fun d : {d // Pass c u d} => d.val (c.input i)) he
    change ((eval c x.val (c.input i)).toNat : F) = ((eval c y.val (c.input i)).toNat : F) at eq
    rw [input_value,input_value] at eq
    exact Andreev.OddPack.cast_bit_injective eq
  · intro d
    obtain ⟨v,hv⟩ := to_valid c u good d.val d.property
    refine ⟨⟨read c v,read_accepted c v⟩,Subtype.ext ?_⟩
    change vector F (eval c (read c v)) = d.val
    rw [hv,show v.val.row = eval c (read c v) from funext (row_eval c v)]

noncomputable def solution (good : Good u) : {x // accepted c x} ≃ {d // Pass c u d} :=
  Equiv.ofBijective (assign c u) (assign_bijective c u good)

theorem at_input (good : Good u) (d : {d // Pass c u d}) (i : Fin n) :
    (d.val (c.input i), (mat c u *ᵥ d.val) (c.input i)) =
      mark F c i (((solution c u good).symm d).val i) := by
  let x := (solution c u good).symm d
  have eq : vector F (eval c x.val) = d.val :=
    congrArg Subtype.val ((solution c u good).apply_symm_apply d)
  rw [input_zero, mark_right c i x.val x.property, ← eq]
  simp [vector,input_value]

#print axioms assign
#print axioms input_value
#print axioms assign_bijective
#print axioms solution
#print axioms at_input

end Andreev.MatrixGate
