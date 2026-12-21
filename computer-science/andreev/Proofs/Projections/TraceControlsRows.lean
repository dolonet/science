import TraceControlsField
import TraceControlsLinear

open Polynomial FiniteDimensional
open scoped BigOperators Classical

namespace DG29.TraceControls

variable {F K X Y D R : Type*} [Field F] [Field K] [Algebra F K]

/-- Every address is either a site with two readings or an auxiliary check.
The site indices are partitioned into data sites and the remaining sites. -/
structure RowSystem (F K X Y D R : Type*) [Field F] [Field K] [Algebra F K] (T : Finset K) where
  address : X ⊕ Y ≃ ↥T
  site : D ⊕ R ≃ X
  readings : X → (K ≃ₗ[F] F × F)
  auxiliary : Y → K →ₗ[F] F
  auxiliary_nonzero : ∀ i, auxiliary i ≠ 0

namespace RowSystem

variable {T : Finset K} (S : RowSystem F K X Y D R T)

def siteAddress (x : X) : K := (S.address (.inl x)).val

def auxAddress (y : Y) : K := (S.address (.inr y)).val

noncomputable def polyFirst (Z : K[X]) (x : X) : F :=
  (S.readings x (Z.eval (S.siteAddress x))).1

noncomputable def polySecond (Z : K[X]) (x : X) : F :=
  (S.readings x (Z.eval (S.siteAddress x))).2

noncomputable def polyAuxiliary (Z : K[X]) (y : Y) : F :=
  S.auxiliary y (Z.eval (S.auxAddress y))

/-- The input promised by the two-readings lemma. The uniqueness clause only requires
the auxiliary constraints and prescribed first readings. -/
def TransferProperty (l : ℕ) (M : (X → F) →ₗ[F] (X → F)) : Prop :=
  ∀ a, ∃ Z : Poly K l, S.polyAuxiliary Z.val = 0 ∧ S.polyFirst Z.val = a ∧
    S.polySecond Z.val = M a ∧
    ∀ Z' : Poly K l, S.polyAuxiliary Z'.val = 0 → S.polyFirst Z'.val = a → Z' = Z

variable [Fintype K] [CharP K 2] [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]
variable (n : ℕ)

noncomputable def rowReading (x : X) : Poly K n →ₗ[Bit] F × F :=
  ((S.readings x).toLinearMap.restrictScalars Bit).comp (rootSample n (S.siteAddress x))

noncomputable def first : Poly K n →ₗ[Bit] (X → F) :=
  LinearMap.pi fun x => (LinearMap.fst Bit F F).comp (S.rowReading n x)

noncomputable def second : Poly K n →ₗ[Bit] (X → F) :=
  LinearMap.pi fun x => (LinearMap.snd Bit F F).comp (S.rowReading n x)

noncomputable def data : Poly K n →ₗ[Bit] (D → F) :=
  LinearMap.pi fun d => (LinearMap.snd Bit F F).comp (S.rowReading n (S.site (.inl d)))

noncomputable def auxChecks : Poly K n →ₗ[Bit] (Y → F) :=
  LinearMap.pi fun y => ((S.auxiliary y).restrictScalars Bit).comp (rootSample n (S.auxAddress y))

/-- The prescribed first readings, the auxiliary checks, and the zero data readings. -/
noncomputable def constraints : Poly K n →ₗ[Bit] ((X → F) × ((Y → F) × (D → F))) :=
  (S.first n).prod ((S.auxChecks n).prod (S.data n))

/-- Select any set of binary coordinates in the second readings of the remaining sites. -/
noncomputable def readout {m : ℕ} (coordinates : F ≃ₗ[Bit] (Fin m → Bit))
    {β : Type*} (π : β ↪ R × Fin m) : Poly K n →ₗ[Bit] (β → Bit) :=
  LinearMap.pi fun j =>
    ((LinearMap.proj (π j).2).comp coordinates.toLinearMap).comp
      ((LinearMap.snd Bit F F).comp (S.rowReading n (S.site (.inr (π j).1))))

@[simp] theorem data_apply (U : Poly K n) (d : D) : S.data n U d = S.second n U (S.site (.inl d)) := rfl

@[simp] theorem readout_apply {m : ℕ} (coordinates : F ≃ₗ[Bit] (Fin m → Bit))
    {β : Type*} (π : β ↪ R × Fin m) (U : Poly K n) (j : β) :
    S.readout n coordinates π U j = coordinates (S.second n U (S.site (.inr (π j).1))) (π j).2 := rfl

/-- All the listed readings can be prescribed simultaneously. -/
theorem readings_surj (hn : T.card ≤ n) (a c : X → F) (e : Y → F) :
    ∃ U : Poly K n, S.first n U = a ∧ S.second n U = c ∧ S.auxChecks n U = e := by
  classical
  have auxSurj (y : Y) : Function.Surjective (S.auxiliary y) := by
    intro w
    have hex : ∃ v, S.auxiliary y v ≠ 0 := by
      by_contra! h
      exact S.auxiliary_nonzero y (LinearMap.ext h)
    obtain ⟨v, hv⟩ := hex
    refine ⟨(w / S.auxiliary y v) • v, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  let values : X ⊕ Y → K := Sum.elim (fun x => (S.readings x).symm (a x, c x))
    (fun y => Classical.choose (auxSurj y (e y)))
  obtain ⟨U, hU⟩ := rootSample_surj T hn (values ∘ S.address.symm)
  have he (z : X ⊕ Y) : rootSample n (S.address z).val U = values z := by
    rw [hU (S.address z)]
    simp
  refine ⟨U, ?_, ?_, ?_⟩
  · funext x
    change (S.readings x (rootSample n (S.siteAddress x) U)).1 = a x
    rw [siteAddress, he]
    exact congrArg Prod.fst ((S.readings x).apply_symm_apply _)
  · funext x
    change (S.readings x (rootSample n (S.siteAddress x) U)).2 = c x
    rw [siteAddress, he]
    exact congrArg Prod.snd ((S.readings x).apply_symm_apply _)
  · funext y
    change S.auxiliary y (rootSample n (S.auxAddress y) U) = e y
    rw [auxAddress, he]
    exact Classical.choose_spec (auxSurj y (e y))

theorem constraints_surj (hn : T.card ≤ n) : Function.Surjective (S.constraints n) := by
  rintro ⟨a, e, cD⟩
  let c : X → F := Sum.elim cD 0 ∘ S.site.symm
  obtain ⟨U, ha, hc, he⟩ := S.readings_surj n hn a c e
  refine ⟨U, Prod.ext ha (Prod.ext he ?_)⟩
  funext d
  change S.data n U d = cD d
  rw [data_apply, hc]
  simp [c]

theorem readout_on_kernel_surj (hn : T.card ≤ n) {m : ℕ}
    (coordinates : F ≃ₗ[Bit] (Fin m → Bit)) {β : Type*} (π : β ↪ R × Fin m) :
    Function.Surjective ((S.readout n coordinates π).comp (S.constraints n).ker.subtype) := by
  classical
  intro u
  let z : R × Fin m → Bit := Function.extend π u 0
  have hz (j : β) : z (π j) = u j := π.injective.extend_apply u 0 j
  let cR : R → F := fun r => coordinates.symm (fun i => z (r, i))
  let c : X → F := Sum.elim 0 cR ∘ S.site.symm
  obtain ⟨U, ha, hc, he⟩ := S.readings_surj n hn 0 c 0
  have hU : S.constraints n U = 0 := by
    refine Prod.ext ha (Prod.ext he ?_)
    funext d
    change S.data n U d = 0
    rw [data_apply, hc]
    simp [c]
  refine ⟨⟨U, LinearMap.mem_ker.mpr hU⟩, ?_⟩
  funext j
  change S.readout n coordinates π U j = u j
  rw [readout_apply, hc]
  simp only [c, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, cR,
    LinearEquiv.apply_symm_apply]
  exact hz j

theorem lift_readings {l : ℕ} (hT : T.card = 2 * l) (Z : Poly K l) :
    S.first (3 * l) (liftPolynomial T hT Z) = S.polyFirst Z.val ∧
    S.second (3 * l) (liftPolynomial T hT Z) = S.polySecond Z.val ∧
    S.auxChecks (3 * l) (liftPolynomial T hT Z) = S.polyAuxiliary Z.val := by
  refine ⟨?_, ?_, ?_⟩
  · funext x
    change (S.readings x (rootSample (3 * l) (S.siteAddress x) (liftPolynomial T hT Z))).1 = _
    rw [siteAddress, lift_rootSample T hT Z (S.address (.inl x)).property]
    rfl
  · funext x
    change (S.readings x (rootSample (3 * l) (S.siteAddress x) (liftPolynomial T hT Z))).2 = _
    rw [siteAddress, lift_rootSample T hT Z (S.address (.inl x)).property]
    rfl
  · funext y
    change S.auxiliary y (rootSample (3 * l) (S.auxAddress y) (liftPolynomial T hT Z)) = _
    rw [auxAddress, lift_rootSample T hT Z (S.address (.inr y)).property]
    rfl

end RowSystem
end DG29.TraceControls
