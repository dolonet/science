import ReadMap

namespace Andreev.Bit

open FiniteDimensional

variable {K : Type} [Field K] [Fintype K] {p h u : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]

private def artinSchreier : K →ₗ[ZMod p] K :=
  let frob : K →ₐ[ZMod p] K :=
    { _root_.frobenius K p with
      commutes' := fun a => by
        change (algebraMap (ZMod p) K a) ^ p = algebraMap (ZMod p) K a
        rw [← map_pow, ZMod.pow_card] }
  frob.toLinearMap - LinearMap.id

private theorem artinSchreier_apply (a : K) :
    (artinSchreier : K →ₗ[ZMod p] K) a = a ^ p - a := rfl

private theorem coordinate_range_rank
    (e : K ≃ₗ[ZMod p] (Fin h → ZMod p)) (hq : Fintype.card K = p ^ h) :
    finrank (ZMod p) (LinearMap.range (e.toLinearMap.comp artinSchreier)) + 1 = h := by
  let f := e.toLinearMap.comp artinSchreier
  let ι := algebraMap (ZMod p) K
  have hker : LinearMap.ker f = LinearMap.range (Algebra.linearMap (ZMod p) K) := by
    ext z
    constructor
    · intro hz
      have hz' : z ^ p = z := by
        have hzero : e (artinSchreier z) = e 0 :=
          (LinearMap.mem_ker.mp hz).trans (map_zero e).symm
        exact sub_eq_zero.mp (by simpa only [artinSchreier_apply] using e.injective hzero)
      exact Andreev.PowerDescent.exists_preimage_of_pow_card_eq ι (by rwa [ZMod.card])
    · rintro ⟨a, rfl⟩
      change e ((ι a) ^ p - ι a) = 0
      rw [← map_pow, ZMod.pow_card, sub_self, map_zero]
  have hkerRank : finrank (ZMod p) (LinearMap.ker f) = 1 := by
    rw [hker, LinearMap.finrank_range_of_inj ι.injective, finrank_self]
  have hdim : finrank (ZMod p) K = h := by
    have hc := card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [ZMod.card, hq] at hc
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hc.symm
  simpa only [hkerRank, hdim] using f.finrank_range_add_finrank_ker

/-- Some coordinate vector lies outside the Artin–Schreier image. -/
theorem exists_drop (e : K ≃ₗ[ZMod p] (Fin h → ZMod p))
    (hq : Fintype.card K = p ^ h) (hh : 0 < h) :
    ∃ j : Fin h, ∀ a : K, e (a ^ p - a) ≠ Pi.single j 1 := by
  classical
  let image := LinearMap.range (e.toLinearMap.comp artinSchreier)
  by_contra! hmiss
  have hall (j : Fin h) : Pi.single j (1 : ZMod p) ∈ image := by
    obtain ⟨a, ha⟩ := hmiss j
    exact ⟨a, ha⟩
  have htop : image = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun (ZMod p) (Fin h)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [Pi.basisFun_apply, LinearMap.stdBasis_apply]
    exact hall j
  have hrank : finrank (ZMod p) image = h - 1 :=
    Nat.eq_sub_of_add_eq (coordinate_range_rank e hq)
  rw [htop, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
  exact (Nat.ne_of_gt (Nat.sub_lt hh Nat.zero_lt_one)) hrank

/-- Dropping a coordinate with its unit vector outside the image gives an
explicit projection that remains surjective on that image. -/
theorem drop_form (e : K ≃ₗ[ZMod p] (Fin h → ZMod p))
    (hq : Fintype.card K = p ^ h) (hu : u < h) (j : Fin h)
    (hj : ∀ a : K, e (a ^ p - a) ≠ Pi.single j 1) :
    ∃ η ℓ : K →ₗ[ZMod p] (Fin u → ZMod p),
      Function.Surjective ℓ ∧ (∀ a, η (a ^ p - a) = ℓ a) ∧
        ∀ (a : K) (k : Fin u),
          η a k = e a ⟨if k.val < j.val then k.val else k.val + 1, by split <;> omega⟩ := by
  classical
  let index (k : Fin u) : Fin h :=
    ⟨if k.val < j.val then k.val else k.val + 1, by split <;> omega⟩
  have hindex : Function.Injective index := by
    intro k l hkl
    have hv := congrArg Fin.val hkl
    change (if k.val < j.val then k.val else k.val + 1) =
      (if l.val < j.val then l.val else l.val + 1) at hv
    apply Fin.ext
    split at hv <;> split at hv <;> omega
  have hskip (k : Fin u) : j ≠ index k := by
    intro heq
    have hv := congrArg Fin.val heq
    change j.val = (if k.val < j.val then k.val else k.val + 1) at hv
    split at hv <;> omega
  let read := LinearMap.funLeft (ZMod p) (ZMod p) index
  let η := read.comp e.toLinearMap
  let ℓ := η.comp artinSchreier
  refine ⟨η, ℓ, ?_, fun _ => rfl, fun _ _ => rfl⟩
  let image := LinearMap.range (e.toLinearMap.comp artinSchreier)
  let unit : Fin h → ZMod p := Pi.single j 1
  let line := Submodule.span (ZMod p) {unit}
  have hunit : unit ≠ 0 := by
    intro hzero
    have h := congrFun hzero j
    simp [unit] at h
  have hmissing : unit ∉ image := by
    rintro ⟨a, ha⟩
    exact hj a ha
  have htop : image ⊔ line = ⊤ := by
    apply Submodule.eq_top_of_disjoint
    · rw [finrank_span_singleton hunit, finrank_fintype_fun_eq_card, Fintype.card_fin]
      exact coordinate_range_rank e hq
    · exact (Submodule.disjoint_span_singleton' hunit).mpr hmissing
  intro target
  obtain ⟨x, hx⟩ :=
    LinearMap.funLeft_surjective_of_injective (ZMod p) (ZMod p) index hindex target
  have hxsum : x ∈ image ⊔ line := by rw [htop]; exact Submodule.mem_top
  obtain ⟨_, ⟨a, rfl⟩, _, hb, hab⟩ := Submodule.mem_sup.mp hxsum
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
  refine ⟨a, ?_⟩
  have hzero : read unit = 0 := by
    ext k
    change unit (index k) = (0 : ZMod p)
    simp [unit, Pi.single, Function.update_noteq (Ne.symm (hskip k))]
  rw [← hx, ← hab, map_add, map_smul, hzero, smul_zero, add_zero]
  rfl

#print axioms Andreev.Bit.exists_drop
#print axioms Andreev.Bit.drop_form

end Andreev.Bit
