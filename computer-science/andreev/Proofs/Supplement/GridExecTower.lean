import GridExec

/-! Deterministic witness selection for the fourth-power specialization of D.1. -/
namespace DG285.Plane
open Grid

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [DecidableEq K]
    {s : ℕ}

private def firstWitness (e : Enumeration K) (test : K → Bool) : K :=
  (e.elements.find? test).getD 0

private theorem firstWitness_correct (e : Enumeration K) (test : K → Bool)
    (existsWitness : ∃ x, test x = true) : test (firstWitness e test) = true := by
  unfold firstWitness
  cases h : e.elements.find? test with
  | none =>
    obtain ⟨x, hx⟩ := existsWitness
    exact (List.find?_eq_none.mp h x (e.complete x) hx).elim
  | some x => exact List.find?_some h

/-- Keep the computable Frobenius map and select the two tower elements by
scanning the supplied field order. The abstract tower justifies the existence
of witnesses in the proof fields. -/
def towerFromEnumeration (a : Parameters F K s) (e : Enumeration K) : Tower F K := by
  let q := Fintype.card F
  let σ : K →+* K :=
    { toFun := fun x => x ^ q
      map_one' := one_pow q
      map_mul' := fun x y => mul_pow x y q
      map_zero' := zero_pow Fintype.card_ne_zero
      map_add' := fun x y => by
        change (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F
        rw [a.base]
        exact frobenius_add a.prime a.characteristic x y }
  let ωTest := fun x : K => decide (σ x ≠ x ∧ σ (σ x) = x)
  let γTest := fun x : K => decide (σ (σ x) ≠ x)
  have σ_eq (x : K) : σ x = a.tower.σ x := (a.tower.pow x).symm
  have ω_exists : ∃ x, ωTest x = true := by
    refine ⟨a.tower.ω, (decide_eq_true_iff _).mpr ?_⟩
    simp only [σ_eq]
    exact ⟨a.tower.moving, a.tower.square⟩
  have γ_exists : ∃ x, γTest x = true := by
    refine ⟨a.tower.γ, (decide_eq_true_iff _).mpr ?_⟩
    simp only [σ_eq]
    exact a.tower.outside
  have hω := (decide_eq_true_iff _).mp (firstWitness_correct e ωTest ω_exists)
  have hγ := (decide_eq_true_iff _).mp (firstWitness_correct e γTest γ_exists)
  exact
    { emb := a.emb
      σ := σ
      pow := fun _ => rfl
      fix := fun x => by
        rw [σ_eq]
        exact a.tower.fix x
      ω := firstWitness e ωTest
      moving := hω.1
      square := hω.2
      γ := firstWitness e γTest
      outside := hγ }

#print axioms firstWitness
#print axioms towerFromEnumeration

end DG285.Plane
