import Storage
import Mathlib.RingTheory.AdjoinRoot

namespace Andreev.Trace

open Polynomial Finset

variable {K I : Type} [Field K] [Fintype I]
  {Q B : I → K[X]} {M C : K[X]} {m : ℕ}

private theorem Storage.dvd_of_factor_dvd (st : Storage Q B M C m) {F : K[X]}
    (h : ∀ i, Q i ∣ F) : M ∣ F := by
  rw [st.product]
  apply Fintype.prod_dvd_of_coprime _ h
  intro i j hij
  refine ((st.irred i).coprime_or_dvd (Q j)).resolve_right ?_
  intro hd
  exact hij (st.distinct (eq_of_monic_of_associated (st.monic i) (st.monic j)
    ((st.irred i).associated_of_dvd (st.irred j) hd)))

private theorem Storage.factor_dvd (st : Storage Q B M C m) (i : I) : Q i ∣ M := by
  classical
  rw [st.product]
  exact Finset.dvd_prod_of_mem Q (Finset.mem_univ i)

theorem Storage.store_low [Nonempty I] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (st : Storage Q B M C m) (a : I → ZMod p) : (store B a).natDegree < M.natDegree := by
  have hM : 0 < M.natDegree := by
    rw [st.mdeg]
    exact Nat.mul_pos (by decide) Fintype.card_pos
  unfold store
  apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ (n := M.natDegree - 1) _ ?_)
  · omega
  · intro i _
    have hi := (natDegree_C_mul_le (algebraMap (ZMod p) K (a i)) (B i)).trans_lt (st.lower i)
    omega

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

/-- The residue at each factor vanishes on all summands except its own digit. -/
private theorem Storage.store_mk (st : Storage Q B M C m) (a : I → ZMod p) (i : I) :
    AdjoinRoot.mk (Q i) (store B a) =
      algebraMap (ZMod p) (AdjoinRoot (Q i)) (a i) * AdjoinRoot.mk (Q i) C := by
  classical
  unfold store
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_mul, ← AdjoinRoot.mk_eq_mk.mpr (st.residue i)]
    rfl
  · intro j _ hji
    rw [map_mul, AdjoinRoot.mk_eq_zero.mpr (st.other i j hji.symm), mul_zero]
  · simp

private theorem Storage.mk_C_ne_zero (st : Storage Q B M C m) (i : I) :
    AdjoinRoot.mk (Q i) C ≠ 0 :=
  fun h => st.unit i (AdjoinRoot.mk_eq_zero.mp h)

theorem Storage.store_inj (st : Storage Q B M C m) :
    Function.Injective (store (p := p) B) := by
  intro a b hab
  funext i
  letI : Fact (Irreducible (Q i)) := ⟨st.irred i⟩
  have he := congrArg (AdjoinRoot.mk (Q i)) hab
  rw [st.store_mk a i, st.store_mk b i] at he
  exact (algebraMap (ZMod p) (AdjoinRoot (Q i))).injective
    (mul_right_cancel₀ (st.mk_C_ne_zero i) he)

theorem Storage.store_delta (st : Storage Q B M C m) (a : I → ZMod p) :
    M ∣ delta p C (store B a) := by
  apply st.dvd_of_factor_dvd
  intro i
  apply AdjoinRoot.mk_eq_zero.mp
  rw [delta, map_sub, map_pow, map_mul, map_pow, st.store_mk a i, sub_eq_zero, mul_pow,
    ← map_pow]
  have ha : a i ^ p = a i := by
    simpa only [ZMod.card] using FiniteField.pow_card (a i)
  rw [ha]
  have hc_pow : (AdjoinRoot.mk (Q i) C) ^ (p - 1) * AdjoinRoot.mk (Q i) C =
      (AdjoinRoot.mk (Q i) C) ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  rw [← hc_pow]
  ac_rfl

private theorem Storage.recover_factor (st : Storage Q B M C m) {G : K[X]}
    (hd : M ∣ delta p C G) (i : I) :
    ∃ a : ZMod p, AdjoinRoot.mk (Q i) G =
      algebraMap (ZMod p) (AdjoinRoot (Q i)) a * AdjoinRoot.mk (Q i) C := by
  letI : Fact (Irreducible (Q i)) := ⟨st.irred i⟩
  let g := AdjoinRoot.mk (Q i) G
  let c := AdjoinRoot.mk (Q i) C
  have hc : c ≠ 0 := st.mk_C_ne_zero i
  have hd' := AdjoinRoot.mk_eq_zero.mpr ((st.factor_dvd i).trans hd)
  rw [delta, map_sub, map_pow, map_mul, map_pow, sub_eq_zero] at hd'
  change g ^ p = c ^ (p - 1) * g at hd'
  have hc_pow : c ^ (p - 1) * c = c ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  have hf : (g / c) ^ p = g / c := by
    rw [div_pow]
    apply (div_eq_div_iff (pow_ne_zero p hc) hc).mpr
    calc
      g ^ p * c = c ^ (p - 1) * g * c := by rw [hd']
      _ = g * (c ^ (p - 1) * c) := by ac_rfl
      _ = g * c ^ p := by rw [hc_pow]
  obtain ⟨a, ha⟩ := Andreev.PowerDescent.exists_preimage_of_pow_card_eq
    (algebraMap (ZMod p) (AdjoinRoot (Q i))) (by simpa only [ZMod.card] using hf)
  exact ⟨a, (div_eq_iff hc).mp ha.symm⟩

theorem Storage.recover [Nonempty I] (st : Storage Q B M C m) {G : K[X]}
    (hg : G.natDegree < M.natDegree) (hd : M ∣ delta p C G) :
    ∃ a : I → ZMod p, G = store B a := by
  classical
  choose a ha using st.recover_factor hd
  refine ⟨a, sub_eq_zero.mp ?_⟩
  have hdiv : M ∣ G - store B a :=
    st.dvd_of_factor_dvd (fun i => AdjoinRoot.mk_eq_mk.mp ((ha i).trans (st.store_mk a i).symm))
  have hdeg := (natDegree_sub_le G (store B a)).trans_lt (max_lt hg (st.store_low a))
  by_contra hn
  exact (not_le_of_gt hdeg) (natDegree_le_of_dvd hdiv hn)

#print axioms Storage.store_low
#print axioms Storage.store_inj
#print axioms Storage.store_delta
#print axioms Storage.recover

end Andreev.Trace
