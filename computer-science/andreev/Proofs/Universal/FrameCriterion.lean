import RawWord

namespace Andreev.Bit

open DG29.TraceControls

variable {F : Type} [Field F] [Fintype F] [Algebra Bit F] {m : ℕ} {a : F}

theorem FullWords.bijective (good : FullWords a m) (card : Fintype.card F = 2 ^ m) :
    Function.Bijective (fun i : Fin (2 ^ m) => rawWord a m i.val) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨good, by rw [Fintype.card_fin, card]⟩

theorem FullWords.frame (good : FullWords a m) (card : Fintype.card F = 2 ^ m) :
    ∃ e : BitFrame F m, e.alpha = a := by
  classical
  let L : (Fin m → Bit) →ₗ[Bit] F :=
    { toFun := fun b => ∑ i : Fin m, b i • a ^ i.val
      map_add' := by
        intro b c
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r b
        simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply] }
  have onto : Function.Surjective L := by
    intro x
    obtain ⟨v, hv⟩ := (good.bijective card).surjective x
    exact ⟨fun i => scalarBit (v.val.testBit i.val), hv⟩
  have bij : Function.Bijective L :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto, by
      rw [Fintype.card_fun, Fintype.card_fin, card, ZMod.card]⟩
  let e := LinearEquiv.ofBijective L bij
  refine ⟨⟨a, e.symm, ?_⟩, rfl⟩
  intro i j
  let u : Fin m → Bit := fun k => if k = i then 1 else 0
  have hu : e u = a ^ i.val := by
    change (∑ k : Fin m, u k • a ^ k.val) = a ^ i.val
    rw [Finset.sum_eq_single i]
    · simp [u]
    · intro k _ hki
      simp [u, hki]
    · simp
  rw [← hu, e.symm_apply_apply]

#print axioms Andreev.Bit.FullWords.bijective
#print axioms Andreev.Bit.FullWords.frame

end Andreev.Bit
