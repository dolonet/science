import PaperRepresentation
import MatrixReduction

namespace Andreev.Paper

open Andreev.Bit Andreev.Projection Andreev.Unroll DG285.Membership.FieldInput

/-- The actual matrix computed from w. In nonzero mode translate by
the image of the extra accepting input, making zero fit every list. -/
def OutputOf (w : Construction) (i : BuildInput) (M : i.Cells) (nz : Bool) : Prop :=
  let e := index i.f i.monic
  let base := entries e (w i)
  if nz then ∃ a : {a // i.c.accepted a}, a.val = zeroAssignment _ ∧
    M = offsetMatrix e base (forwardPoly (w i) a)
  else M = base

/-- A single table constructor serves all verifiers. On each string the
reduction computes a promised request and the serialized matrix obtained
from it. Original witnesses correspond to all eligible polynomials. -/
def Compiled (w : Construction) (u : FieldScope) (nz : Bool) (k : ℕ → ℕ) : Prop :=
  ∀ (p : Polynomial ℕ) (R : BitRelation), FixedVerifier p R →
    ∃ (f : List Bool → BuildInput) (M : ∀ x, (f x).Cells),
      WordTime id (fun x => (f x).word) ∧ WordTime id (fun x => (f x).binary (M x)) ∧
      ∀ x, (f x).atOrder u k ∧ OutputOf w (f x) (M x) nz ∧
        (nz = true → ∀ j, M x (finProdFinEquiv (j,(index (f x).f (f x).monic).symm 0)) = true) ∧
        Nonempty ({b : Fin (p.eval x.length) → Bool // R x (List.ofFn b)} ≃
          {g : BoundedPolynomial (AdjoinRoot (f x).f) (f x).k //
            Eligible (index (f x).f (f x).monic) (M x) nz g})

variable {w : Construction} {u : FieldScope} {nz : Bool} {k : ℕ → ℕ}

/-- The binary encoding introduces neither extra witnesses nor multiplicity. -/
theorem Compiled.reduces (h : Compiled w u nz k) :
    WitnessReduction (matrixWitness u nz k) := by
  intro p R hr
  obtain ⟨f,M,_,write,exactly⟩ := h p R hr
  refine ⟨_,write,?_⟩
  intro x
  obtain ⟨order,_,zero,⟨e⟩⟩ := exactly x
  exact ⟨e.trans ((f x).toWitness (M x) order zero)⟩

theorem compile (build : BuildTime w) (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime)
    (nz : Bool) (cap : WordTime marks (fun q => marks (k q)))
    (B : ℕ) (hk : ∀ q ≥ B, DG285.Plane.johnson q ≤ k q ∧ k q ≤ q / 3) :
    Compiled w u nz k := by
  intro p R hr
  cases nz with
  | false =>
    obtain ⟨m,c,time,ok⟩ := verifier_circuits p hr.1
    let f (x : List Bool) := prep u hu k B hk (c x)
    let e (x) := index (f x).f (f x).monic
    let M (x) := entries (e x) (w (f x))
    have env := prep_time u hu cap B hk c time
    refine ⟨f,M,env,BuildInput.binary_time f M env (env.trans (build.cells.reindex f)),?_⟩
    intro x
    refine ⟨prep_atOrder u hu k B hk (c x),rfl,(fun h => by cases h),?_⟩
    exact ⟨(Equiv.subtypeEquivRight (fun b => (ok x b).symm)).trans
      (entriesEligible (e x) (w (f x))).symm⟩
  | true =>
    obtain ⟨m,c,time,ok⟩ := flagged_circuits hr
    let f (x : List Bool) := prep u hu k B hk (c x)
    let e (x) := index (f x).f (f x).monic
    let a (x) : {b // (f x).c.accepted b} := ⟨zeroAssignment _,(ok x).1⟩
    let M (x) := offsetMatrix (e x) (entries (e x) (w (f x))) (forwardPoly (w (f x)) (a x))
    have env := prep_time u hu cap B hk c time
    refine ⟨f,M,env,BuildInput.binary_time f M env (build.offset f env (fun x => (ok x).1)),?_⟩
    intro x
    refine ⟨prep_atOrder u hu k B hk (c x),?_,?_,?_⟩
    · exact ⟨a x,rfl,rfl⟩
    · exact fun _ => offset_zero _ _ _ (forward_fits (e x) (w (f x)) (a x))
    · exact ⟨(flagEquiv (ok x).2).symm.trans (offsetEntries (e x) (w (f x)) (a x)).symm⟩

#print axioms Compiled.reduces
#print axioms compile

end Andreev.Paper
