import Specialize

namespace DG29.Specialize
open DG285 DG285.Grid DG285.Plane Andreev.Projection DG285.Membership
open scoped Classical
noncomputable section

variable {I W K : Type} [Field K] {n s k q : ℕ}
variable (c : Circuit n s) (e : (I ⊕ W) ≃ Fin n)

def wireTable (f : Fin q ≃ K) (S : K → K → Cell I) (u : I → Bool) : Tables q :=
  Tables.ofField f (fun x y => Cell.bit u (S (f x) (f y)))

def numbered (r : Result K c k) (f : Fin q ≃ K) (u : I → Bool) :
    Membership.Fitting f (wireTable f (build c e r) u) k ≃ Words c e r u :=
  Equiv.subtypeEquiv (Equiv.refl _) (by
    intro p
    change (∀ x, Cell.bit u (build c e r (f x) (f (f.symm (p.val.eval (f x))))) = true) ↔
      ∀ x, Cell.bit u (build c e r x (p.val.eval x)) = true
    simp only [Equiv.apply_symm_apply]
    constructor
    · intro h x; obtain ⟨a,rfl⟩ := f.surjective x; exact h a
    · exact fun h x => h (f x))

def Verified (K : Type) [Field K] [Fintype K] (k : ℕ) : Prop :=
  let q := Fintype.card K
  ∃ (f : Fin q ≃ K) (S : K → K → Cell I),
    (verifier (f.symm 0) k).gates ≤ 24 * (q+1)^6 ∧
    Fintype.card (Slot (Fin q) k × Fin q) ≤ (q+1)^3 ∧
    ∀ u : I → Bool,
      let T := wireTable f S u
      T.valid f ∧
      Nonempty (Membership.Fitting f T k ≃ Yes c e u) ∧
      Nonempty ({bits : Bits q k // (verifier (f.symm 0) k).eval (T.wire bits) = true} ≃
        Yes c e u)

theorem verified_of_exact [Fintype K] (h : Exact K c k) (hk : k < Fintype.card K) :
    Verified c e K k := by
  obtain ⟨_,r,_⟩ := h
  let f := (Fintype.equivFin K).symm
  refine ⟨f,build c e r,verifier_gate_bound_pow _ hk,certificate_bit_bound hk,?_⟩
  intro u
  let E := (numbered c e r f u).trans (solutionEquiv c e r u)
  have valid : (wireTable f (build c e r) u).valid f := Tables.ofField_valid f _
  exact ⟨valid,⟨E⟩,⟨(acceptingEquiv _ f valid).symm.trans E⟩⟩

/-- One matrix of constants and signed instance bits works for all instances
of a fixed verifier. The selected field depends only on size and p.
All equivalences concern the same allowed-cell table and verifier. -/
theorem verifier_to_matrix (p : ℕ) [Fact p.Prime] :
    ∃ m : ℕ, m ≠ 0 ∧
    let K := GaloisField p (m*4)
    let q := Fintype.card K
    q ≤ p^4 * 1048576 * ((p+1)*s+1)^6 ∧ Verified c e K (johnson q) := by
  obtain ⟨m,hm,hq,h⟩ := fixed_at_johnson p (size_ge_two c)
  have h2 : 2 ≤ Fintype.card (GaloisField p (m*4)) := Fintype.one_lt_card
  have := third _ h2
  exact ⟨m,hm,hq,verified_of_exact c e (h n c) (by omega)⟩

#print axioms numbered
#print axioms verified_of_exact
#print axioms verifier_to_matrix
end
end DG29.Specialize
