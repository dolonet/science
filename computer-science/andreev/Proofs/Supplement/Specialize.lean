import FixedFamily
import MembershipVerifier

/-! Specializing part of the input of a Boolean verifier. Each output
cell, as a function of the instance, is a constant or one literal.
This proves an exact per-length reduction; uniformity is a separate issue. -/
namespace DG29.Specialize
open DG285 DG285.Grid DG285.Plane Andreev.Projection
open scoped Classical
noncomputable section

inductive Cell (I : Type) where
  | constant (b : Bool)
  | literal (i : I) (b : Bool)

variable {I W K : Type} [Field K] {n s k : ℕ}

def Cell.bit (u : I → Bool) : Cell I → Bool
  | .constant b => b
  | .literal i b => decide (u i = b)

variable (c : Circuit n s) (e : (I ⊕ W) ≃ Fin n) (r : Result K c k)

abbrev Yes (u : I → Bool) :=
  {w : W → Bool // accepted c (Sum.elim u w ∘ e.symm)}

def index (i : I) := e (Sum.inl i)

def build (x y : K) : Cell I :=
  if r.rep.marked x y then
    if h : ∃ i, r.rep.address (index e i) = x then
      .literal h.choose (r.rep.read (index e h.choose) y)
    else .constant true
  else .constant false

theorem bit_iff (u : I → Bool) (x y : K) :
    Cell.bit u (build c e r x y) = true ↔
      r.rep.marked x y ∧
        ∀ i, r.rep.address (index e i) = x → r.rep.read (index e i) y = u i := by
  by_cases hm : r.rep.marked x y
  · by_cases h : ∃ i, r.rep.address (index e i) = x
    · simp only [build,if_pos hm,dif_pos h,Cell.bit,decide_eq_true_eq,hm,true_and]
      constructor
      · intro hv i hi
        have eq : h.choose = i :=
          Sum.inl.inj (e.injective (r.rep.address.injective (h.choose_spec.trans hi.symm)))
        exact eq ▸ hv.symm
      · exact fun hv => (hv h.choose h.choose_spec).symm
    · simp only [build,if_pos hm,dif_neg h,Cell.bit,hm,true_and, true_iff]
      exact fun i hi => (h ⟨i,hi⟩).elim
  · simp [build, hm, Cell.bit]

def Words (u : I → Bool) :=
  {f : BoundedPolynomial K k // ∀ x, Cell.bit u (build c e r x (f.val.eval x)) = true}

def baseEquiv :
    {f // r.rep.toTable.Contains f} ≃ {a // accepted c a} :=
  r.rep.equiv.trans (Equiv.subtypeEquiv (Equiv.refl _) (by
    intro x
    rw [r.onBits]
    exact Iff.rfl))

theorem base_read (p : {f // r.rep.toTable.Contains f}) (i : Fin n) :
    (baseEquiv c r p).val i = r.rep.read i (p.val.val.eval (r.rep.address i)) := by
  rw [← r.onPoly]
  exact (r.rep.read_eq p i).symm

def restrictEquiv (u : I → Bool) :
    Words c e r u ≃ {p : {f // r.rep.toTable.Contains f} //
        ∀ i, (baseEquiv c r p).val (index e i) = u i} where
  toFun p := by
    have h := fun x => (bit_iff c e r u x _).mp (p.property x)
    refine ⟨⟨p.val, fun x => ?_⟩, ?_⟩
    · rw [r.onPoly]
      exact (h x).1
    · intro i
      rw [base_read]
      exact (h _).2 i rfl
  invFun p := by
    refine ⟨p.val.val, fun x => (bit_iff c e r u x _).mpr ⟨?_,?_⟩⟩
    · rw [← r.onPoly]
      exact p.val.property x
    · intro i hi
      rw [← hi,← base_read]
      exact p.property i
  left_inv _ := rfl
  right_inv _ := rfl

def splitEquiv (u : I → Bool) :
    {a : {x // accepted c x} // ∀ i, a.val (index e i) = u i} ≃ Yes c e u := by
  have split (a : Fin n → Bool) (h : ∀ i, a (index e i) = u i) :
      Sum.elim u (fun w => a (e (.inr w))) ∘ e.symm = a := by
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [Function.comp_apply, e.symm_apply_apply]
    cases i with
    | inl i => exact (h i).symm
    | inr w => rfl
  exact
    { toFun := fun a => ⟨fun w => a.val.val (e (.inr w)), by
        rw [split _ a.property]; exact a.val.property⟩
      invFun := fun w => ⟨⟨_,w.property⟩, by
        intro i; simp [index]⟩
      left_inv := fun a => Subtype.ext (Subtype.ext (split _ a.property))
      right_inv := fun w => Subtype.ext (by funext i; simp) }

def solutionEquiv (u : I → Bool) : Words c e r u ≃ Yes c e u :=
  (restrictEquiv c e r u).trans ((Equiv.subtypeEquiv (baseEquiv c r)
    (q := fun a => ∀ i, a.val (index e i) = u i) (fun _ => Iff.rfl)).trans (splitEquiv c e u))

#print axioms bit_iff
#print axioms solutionEquiv

end
end DG29.Specialize
