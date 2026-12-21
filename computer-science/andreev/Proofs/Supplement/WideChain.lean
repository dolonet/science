import WideSize
import GeneralTower
import VerifierChain

namespace DG29.Wide
open DG285 DG285.Grid DG285.Plane DG29.NW DG29.Specialize
open scoped Classical
noncomputable section

variable (p : ℕ) [hp : Fact p.Prime] (k : ℕ → ℕ) (N r : ℕ)

theorem projection (hr : 2 ≤ r) (h : Margin p k N r) (R : Type) [Field R] :
    PProjection (ExtNW p R k) (HC R) := by
  let B := p*(N+8*512+3)
  refine ⟨B^(2*r),3*(2*r),?_⟩
  intro i
  obtain ⟨s,c,hs,hc⟩ := verifier_size i
  obtain ⟨m,hm,hl,hu⟩ := choose_base p N s
  let q := p^(m*(2*r))
  have hq : q = (p^m)^(2*r) := pow_mul _ _ _
  have h3 : 3 ≤ q := by
    rw [hq]
    exact (show 3 ≤ p^m by omega).trans (Nat.le_self_pow (by omega : 2*r ≠ 0) _)
  have he := extIndex_at_power p (show q = p^(m*(2*r)) from rfl) h3
  refine ⟨q-3,?_,projection_of_exact c (0 : Vert i) finProdFinEquiv hc
    (generalLinesExact p m r hm hr he c (size_room p k N r hm hr hl he h))⟩
  have hb : p^m ≤ B*(i+1)^3 := by
    dsimp [B]
    rw [mul_assoc]
    apply hu.trans
    apply Nat.mul_le_mul_left
    have hh := Nat.mul_le_mul_left (N+3) (Nat.one_le_pow 3 (i+1) (by omega))
    ring_nf at hs hh ⊢
    omega
  calc
    _ ≤ q := Nat.sub_le _ _
    _ = _ := hq
    _ ≤ (B*(i+1)^3)^(2*r) := Nat.pow_le_pow_left hb _
    _ = _ := by rw [mul_pow,← pow_mul]

theorem power_result {θ : ℝ} (pos : 0 < θ) (h : PowerMargin p k N θ)
    (hk : ∀ q ≥ 2, k q < q) (R : Type) [Field R] :
    FormulaVNP R (fun j => extIndex p j × extIndex p j) (ExtNW p R k) ∧
    PProjection (ExtNW p R k) (HC R) := by
  obtain ⟨r,hr,h'⟩ := integer_margin p k N pos h
  refine ⟨?_,projection p k N r hr h' R⟩
  apply extension_vnp p R (fun j => k (Fintype.card (extIndex p j)))
  intro j
  rw [← extIndex_card]
  exact hk _ Fintype.one_lt_card

/-- The order of the field grows at most polynomially in s for fixed
p, cutoff N and exponent. The whole matrix consists of literals/constants. -/
theorem verifier_range {θ : ℝ} (pos : 0 < θ) (h : PowerMargin p k N θ)
    (hk : ∀ q ≥ 2, k q < q) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ {I W : Type} {n s : ℕ} (c : Circuit n s) (e : (I ⊕ W) ≃ Fin n),
      ∃ m : ℕ, m ≠ 0 ∧
        let K := GaloisField p (m*(2*r))
        let q := Fintype.card K
        q ≤ (p*(N+8*s+3))^(2*r) ∧ Verified c e K (k q) := by
  obtain ⟨r,hr,h'⟩ := integer_margin p k N pos h
  refine ⟨r,hr,?_⟩
  intro I W n s c e
  obtain ⟨m,hm,hl,hu⟩ := choose_base p N s
  have he := GaloisField.card p (m*(2*r)) (Nat.mul_ne_zero hm (by omega))
  refine ⟨m,hm,?_,verified_of_exact c e
    (generalLinesExact p m r hm hr he c (size_room p k N r hm hr hl he h'))
      (hk _ Fintype.one_lt_card)⟩
  dsimp only
  rw [he,pow_mul p m]
  exact Nat.pow_le_pow_left hu _

#print axioms projection
#print axioms power_result
#print axioms verifier_range

end
end DG29.Wide
