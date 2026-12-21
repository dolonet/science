import HCChain

/-! No external complexity theorem is assumed globally. The projection
from NW to HC suffices for the use of the classical HC theorem on paper.
An actual Lean formalization of that external theorem remains separate. -/
namespace DG29.NW
open DG285 DG285.Plane Andreev.Projection MvPolynomial
noncomputable section

variable {R : Type} [Field R]

theorem IsProjection.trans {U V W : Type} {f : MvPolynomial U R}
    {g : MvPolynomial V R} {h : MvPolynomial W R}
    (a : IsProjection f g) (b : IsProjection g h) : IsProjection f h := by
  obtain ⟨σ,hs,rfl⟩ := a
  obtain ⟨τ,ht,rfl⟩ := b
  let ψ := eval₂Hom C τ
  let ρ (u : U) := ψ (σ u)
  have he : eval₂Hom C ρ = ψ.comp (eval₂Hom C σ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,eval₂Hom_C,ψ]
    · intro i
      simp only [RingHom.comp_apply,eval₂Hom_X',ρ]
  refine ⟨ρ,?_,by rw [he]; rfl⟩
  intro i
  rcases hs i with ⟨r,hr⟩ | ⟨j,hj⟩
  · exact Or.inl ⟨r,by simp only [ρ,ψ,hr,eval₂Hom_C]⟩
  · simpa only [ρ,ψ,hj,eval₂Hom_X'] using ht j

theorem PProjection.trans {U V W : ℕ → Type} {f : ∀ i, MvPolynomial (U i) R}
    {g : ∀ i, MvPolynomial (V i) R} {h : ∀ i, MvPolynomial (W i) R}
    (a : PProjection f g) (b : PProjection g h) : PProjection f h := by
  obtain ⟨c,d,u⟩ := a
  obtain ⟨e,l,v⟩ := b
  refine ⟨c*(e+1)^d,l*d,?_⟩
  intro i
  obtain ⟨j,hj,gj⟩ := v i
  obtain ⟨t,ht,ft⟩ := u j
  refine ⟨t,ht.trans ?_,ft.trans gj⟩
  rw [pow_mul,mul_assoc,← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [add_mul,one_mul]
  exact Nat.add_le_add hj (Nat.one_le_pow _ _ (by omega))

theorem cutoff_lt {q : ℕ} (hq : 2 ≤ q) : johnson q < q := by
  have := third q hq
  omega

variable (p : ℕ) [hp : Fact p.Prime]

/-- Every m includes the degree cap; R can have any characteristic.
No size assumption on the circuit or source field is an input. -/
theorem fixed_result (R : Type) [Field R] (k : ℕ → ℕ)
    (hk : ∀ q ≥ 2, k q < q) (N : ℕ)
    (hN : ∀ q ≥ N, johnson q ≤ k q ∧ 3*k q ≤ q) :
    FormulaVNP R (fun j => extIndex p j × extIndex p j) (ExtNW p R k) ∧
    PProjection (ExtNW p R k) (HC R) := by
  refine ⟨?_, fixed_HC p R k N hN⟩
  apply extension_vnp p R (fun j => k (Fintype.card (extIndex p j)))
  intro j
  rw [← extIndex_card]
  exact hk _ Fintype.one_lt_card

theorem fixed_cutoff (R : Type) [Field R] :
    FormulaVNP R (fun j => extIndex p j × extIndex p j) (ExtNW p R johnson) ∧
    PProjection (ExtNW p R johnson) (HC R) :=
  fixed_result p R johnson (fun _ h => cutoff_lt h) 2 (fun q h => ⟨le_rfl,third q h⟩)

/-- Any previously established HC projection composes with the checked
construction. This states the required premise at the target family. -/
theorem transfer_HC {A : ℕ → Type} {f : ∀ i, MvPolynomial (A i) R}
    (h : PProjection (HC R) f) : PProjection (ExtNW p R johnson) f :=
  (fixed_cutoff p R).2.trans h

def PrimeNW (R : Type) [Field R] (k : ℕ → ℕ) (j : ℕ) :=
  nisanWigderson (primeIndex j) R (k (primeAt j))

theorem prime_cutoff_membership (R : Type) [Field R] :
    FormulaVNP R (fun j => primeIndex j × primeIndex j) (PrimeNW R johnson) :=
  prime_vnp R (fun j => johnson (primeAt j)) (fun j => cutoff_lt (primeFact j).out.two_le)

/-- The outstanding input for the prime route. A threshold bounded by a
polynomial in circuit size suffices; no time bound is used for projections. -/
def PrimeRepresentation (k : ℕ → ℕ) : Prop :=
  ∃ A d : ℕ, ∀ {s n : ℕ} (c : Grid.Circuit n s) (j : ℕ),
    A*(s+1)^d ≤ primeAt j → Exact (primeIndex j) c (k (primeAt j))

theorem prime_HC_of_representation (R : Type) [Field R] {k : ℕ → ℕ}
    (h : PrimeRepresentation k) : PProjection (PrimeNW R k) (HC R) := by
  obtain ⟨A,d,hA⟩ := h
  refine ⟨A*513^d,3*d,?_⟩
  intro i
  obtain ⟨s,c,hs,hc⟩ := verifier_size i
  let j := A*(s+1)^d
  have hj : j+1 ≤ primeAt j := Nat.le_nth (fun hf =>
    False.elim (Nat.infinite_setOf_prime hf))
  refine ⟨j,?_,projection_of_exact c (0 : Vert i) finProdFinEquiv hc
    (hA c j (Nat.le_of_succ_le hj))⟩
  have h1 : s+1 ≤ 513*(i+1)^3 := by
    have := Nat.one_le_pow 3 (i+1) (by omega)
    omega
  rw [pow_mul,mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)

#print axioms IsProjection.trans
#print axioms PProjection.trans
#print axioms fixed_result
#print axioms fixed_cutoff
#print axioms transfer_HC
#print axioms prime_cutoff_membership
#print axioms prime_HC_of_representation
end
end DG29.NW
