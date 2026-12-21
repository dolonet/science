import PowerDescent

namespace Andreev.Two

open Polynomial

/-- Each nonzero value fixed by the base-field Frobenius has exactly
`Fintype.card F + 1` preimages under the quadratic norm. -/
theorem norm_fiber {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [DecidableEq K] [Algebra F K] (card : Fintype.card K = Fintype.card F ^ 2)
    (σ : K →+* K) (frob : ∀ t, σ t = t ^ Fintype.card F)
    (δ : K) (fix : σ δ = δ) (ne : δ ≠ 0) :
    (Finset.univ.filter (fun t : K => t * σ t = δ)).card = Fintype.card F + 1 := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hpred : q - 1 + 1 = q := Nat.sub_add_cancel hq.le
  have hδ : δ ^ q = δ := (frob δ).symm.trans fix
  have hδpred : δ ^ (q - 1) = 1 := by
    apply mul_left_cancel₀ ne
    rw [← pow_succ', hpred, hδ, mul_one]
  let f : K[X] := X ^ (q + 1) - C δ
  let g : K[X] := X ^ Fintype.card K - X
  have hf : f ≠ 0 := X_pow_sub_C_ne_zero (Nat.succ_pos q) δ
  have hg : g ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  -- The norm polynomial divides the polynomial of all elements of K.
  have hdvd : f ∣ g := by
    have hexp : (q + 1) * (q - 1) + 1 = Fintype.card K := by
      have hsum : (q + 1) * (q - 1) + (q + 1) = q ^ 2 + q := by
        rw [← Nat.mul_succ, show Nat.succ (q - 1) = q from hpred]
        ring
      change Fintype.card K = q ^ 2 at card
      omega
    have hpow : f ∣ (X ^ (q + 1) : K[X]) ^ (q - 1) - C δ ^ (q - 1) :=
      sub_dvd_pow_sub_pow _ _ _
    rw [← map_pow, hδpred, map_one, ← pow_mul] at hpow
    have hmul := dvd_mul_of_dvd_right hpow (X : K[X])
    rw [mul_sub, ← pow_succ', hexp, mul_one] at hmul
    exact hmul
  -- All elements of K are distinct roots of g and exhaust its degree.
  have hgFinset : g.roots.toFinset = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro t
    rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
    simp [g, FiniteField.pow_card]
  have hgDegree : g.natDegree = Fintype.card K :=
    FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card
  have hgCard : Multiset.card g.roots = g.natDegree := by
    refine le_antisymm (card_roots' g) ?_
    calc
      g.natDegree = g.roots.toFinset.card := by rw [hgDegree, hgFinset, Finset.card_univ]
      _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le _
  have hgNodup : g.roots.Nodup := by
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    rw [hgCard, hgDegree, hgFinset, Finset.card_univ]
  have hfCard := splits_iff_card_roots.mp <|
    splits_of_splits_of_dvd (RingHom.id K) hg (splits_iff_card_roots.mpr hgCard) hdvd
  have hfNodup := Multiset.nodup_of_le (roots.le_of_dvd hg hdvd) hgNodup
  have hFiber : f.roots.toFinset = Finset.univ.filter (fun t : K => t * σ t = δ) := by
    ext t
    rw [Multiset.mem_toFinset, mem_roots hf, IsRoot.def, Finset.mem_filter]
    simp [f, frob, pow_succ', sub_eq_zero, q]
  rw [← hFiber, Multiset.toFinset_card_of_nodup hfNodup, hfCard]
  exact natDegree_X_pow_sub_C

#print axioms norm_fiber

end Andreev.Two
