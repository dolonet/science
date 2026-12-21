import FixedFamily

/-! The line grid over a field of order P^(2r), with r ≥ 2. -/
namespace DG29
open Polynomial DG285 DG285.Grid DG285.Plane
noncomputable section

private theorem exists_not_fixed {L : Type} [Field L] [Fintype L]
    (e : ℕ) (he : 1 < e) (hcard : e < Fintype.card L) :
    ∃ x : L, x ^ e ≠ x := by
  classical
  by_contra! h
  let f : L[X] := X ^ e - X
  have hn := FiniteField.X_pow_card_sub_X_ne_zero (K' := L) he
  have hd := FiniteField.X_pow_card_sub_X_natDegree_eq (K' := L) he
  have hs : (Finset.univ : Finset L).card ≤ f.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x _
    apply (mem_roots (show f ≠ 0 from hn)).mpr
    simp [f, h x]
  rw [Finset.card_univ, show f.natDegree = e from hd] at hs
  exact (not_le_of_gt hcard) hs

variable (p : ℕ) [hp : Fact p.Prime] (m r : ℕ)
variable {K : Type} [Field K] [Fintype K] [CharP K p]

/-- Every supplied field of order (p^m)^(2r) has the witnesses required
by the line grid. The intermediate field comes from the divisor 2 of 2r. -/
def generalTower (hm : m ≠ 0) (hr : 2 ≤ r)
    (hK : Fintype.card K = p ^ (m * (2*r))) :
    Tower (GaloisField p m) K := by
  let P := p ^ m
  have hP : 1 < P := Nat.one_lt_pow hm hp.out.one_lt
  have hF : Fintype.card (GaloisField p m) = P := GaloisField.card p m hm
  let L := GaloisField p (m*2)
  have hL : Fintype.card L = P^2 := by
    rw [GaloisField.card p (m*2) (Nat.mul_ne_zero hm (by decide)), pow_mul]
  have hK' : Fintype.card K = P^(2*r) := by rw [hK, pow_mul]
  let i : GaloisField p m →+* K := subfieldMap p m (2*r) hK
  let j : L →+* K := subfieldMap p (m*2) r (by
    rw [hK, Nat.mul_assoc])
  let σ : K →+* K :=
    { toFun := fun x => x ^ P
      map_one' := one_pow _
      map_mul' := fun x y => mul_pow x y _
      map_zero' := zero_pow (Nat.ne_of_gt (Nat.zero_lt_of_lt hP))
      map_add' := frobenius_add hp.out (CharP.cast_eq_zero K p) }
  have hσ2 (x : K) : σ (σ x) = x ^ P^2 := by
    change (x ^ P) ^ P = x ^ P^2
    rw [← pow_mul, pow_two]
  have hP₂ : P < P^2 := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hP (by decide : 1 < 2)
  have hω : ∃ w : L, w ^ P ≠ w :=
    exists_not_fixed P hP (hL.symm ▸ hP₂)
  let w := Classical.choose hω
  have hw : w ^ P ≠ w := Classical.choose_spec hω
  have hP_K : P^2 < Fintype.card K := by
    rw [hK']
    exact Nat.pow_lt_pow_right hP (by omega)
  have hγ := exists_not_fixed (L := K) (P^2) (hP.trans hP₂) hP_K
  let γ := Classical.choose hγ
  exact
    { emb := i
      σ := σ
      pow := fun x => by
        change x ^ P = x ^ Fintype.card (GaloisField p m)
        rw [hF]
      fix := fun x => by
        change (i x) ^ P = i x
        rw [← map_pow, ← hF]
        exact congrArg i (FiniteField.pow_card x)
      ω := j w
      moving := by
        intro h
        change (j w) ^ P = j w at h
        rw [← map_pow] at h
        exact hw (j.injective h)
      square := by
        rw [hσ2, ← map_pow, ← hL]
        exact congrArg j (FiniteField.pow_card w)
      γ := γ
      outside := by rw [hσ2]; exact Classical.choose_spec hγ }

/-- The same matrix, exact bijection and projection at any degree
satisfying the all-address line grid's room condition. -/
theorem generalLinesExact {n s k : ℕ} (hm : m ≠ 0) (hr : 2 ≤ r)
    (hK : Fintype.card K = p ^ (m * (2*r))) (c : Circuit n s)
    (h : Room (GaloisField p m) K s k) : Exact K c k :=
  exact_at_room (generalTower p m r hm hr hK) c h

/-- The unoptimized Room condition holds throughout the manuscript's
upper range k ≤ q/3 once the internal line degree fits. -/
theorem generalRoomThroughThird {s k : ℕ} (hm : m ≠ 0) (hr : 2 ≤ r)
    (hK : Fintype.card K = p ^ (m * (2*r)))
    (large : 8*(s-1) < p^m) (degree : p^m*(s-1) ≤ k)
    (upper : 3*k ≤ Fintype.card K) : Room (GaloisField p m) K s k := by
  let P := p ^ m
  have hF : Fintype.card (GaloisField p m) = P := GaloisField.card p m hm
  have hP : 1 < P := Nat.one_lt_pow hm hp.out.one_lt
  have hq : P^(2*r) = Fintype.card K := by rw [hK, pow_mul p m]
  have h4 : P^4 ≤ Fintype.card K := by
    rw [← hq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hP₂ : 2 ≤ P^2 := by
    have hh : P ≤ P^2 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < P) (by decide : 1 ≤ 2)
    omega
  have hhalf : 2 * (P*P) ≤ Fintype.card K := by
    calc
      _ = 2 * P^2 := by rw [pow_two]
      _ ≤ P^2 * P^2 := Nat.mul_le_mul_right _ hP₂
      _ = P^4 := by ring
      _ ≤ _ := h4
  refine ⟨by simpa only [hF] using large, ?_, ?_⟩
  · simpa only [D, hF] using degree
  · rw [hF]
    omega

#print axioms generalTower
#print axioms generalLinesExact
#print axioms generalRoomThroughThird

end
end DG29
