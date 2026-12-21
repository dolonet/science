import TraceControlsRows

open Polynomial FiniteDimensional
open scoped BigOperators Classical

namespace DG29.TraceControls

local instance controlsTwoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Outside {K : Type*} (T : Finset K) := {v : K // v ∉ T}

variable {F K X Y D R β : Type*} [Field F] [Field K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype Y] [Fintype D] [Fintype β]
  [CharP K 2] [Algebra F K] [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]
  {T : Finset K} (S : RowSystem F K X Y D R T)

private theorem finiteModuleOfFintype (E : Type*) [Fintype E] [AddCommGroup E] [Module Bit E] :
    Module.Finite Bit E := by
  refine ⟨⟨Finset.univ, ?_⟩⟩
  rw [Finset.coe_univ, Submodule.span_univ]

private theorem constraint_ker_dim {l m : ℕ} (hT : T.card = 2 * l)
    (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m)) :
    finrank Bit ↥(LinearMap.ker (S.constraints (3 * l))) = (4 * l - Fintype.card D) * m := by
  letI : Module.Finite Bit F := finiteModuleOfFintype F
  letI : Module.Finite Bit K := finiteModuleOfFintype K
  let p := (degreeLTEquiv K (3 * l)).restrictScalars Bit
  letI : Module.Finite Bit (Poly K (3 * l)) := Module.Finite.equiv p.symm
  have nF : finrank Bit F = m := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    simpa only [ZMod.card, hF] using (card_eq_pow_finrank (K := Bit) (V := F)).symm
  have nK : finrank Bit K = 2 * m := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    simpa only [ZMod.card, hK] using (card_eq_pow_finrank (K := Bit) (V := K)).symm
  have hp : finrank Bit (Poly K (3 * l)) = (3 * l) * (2 * m) := by
    rw [p.finrank_eq, finrank_pi_fintype]
    simp [nK]
  have hxy : Fintype.card X + Fintype.card Y = 2 * l := by
    simpa only [Fintype.card_sum, Fintype.card_coe, hT] using Fintype.card_congr S.address
  let A := S.constraints (3 * l)
  have he := A.finrank_range_add_finrank_ker
  have hr : LinearMap.range A = ⊤ := LinearMap.range_eq_top.mpr (S.constraints_surj (3 * l) (by omega))
  rw [hr, finrank_top, finrank_prod, finrank_prod, finrank_pi_fintype, finrank_pi_fintype,
    finrank_pi_fintype, hp] at he
  simp only [nF, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  have hd : Fintype.card D ≤ 2 * l := by
    have dX := Fintype.card_le_of_injective (fun d : D => S.site (.inl d))
      (fun _ _ h => Sum.inl.inj (S.site.injective h))
    omega
  have he' : (2 * l + Fintype.card D) * m + finrank Bit ↥(LinearMap.ker A) = 6 * l * m := by
    calc
      _ = Fintype.card X * m + (Fintype.card Y * m + Fintype.card D * m) +
          finrank Bit ↥(LinearMap.ker A) := by rw [← hxy]; ring
      _ = 3 * l * (2 * m) := he
      _ = _ := by ring
  change finrank Bit ↥(LinearMap.ker A) = _
  have hsum : (2 * l + Fintype.card D) + (4 * l - Fintype.card D) = 6 * l := by omega
  have hmul := congrArg (fun z : ℕ => z * m) hsum
  dsimp only at hmul
  rw [add_mul] at hmul
  omega

/-- The actual external trace checks separate the homogeneous correction space. -/
theorem checks_separate {m l : ℕ} (hT : T.card = 2 * l) (hsize : 2 * T.card ≤ 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) (M : (X → F) →ₗ[F] (X → F))
    (htransfer : S.TransferProperty l M) (W : ↥(LinearMap.ker (S.constraints (3 * l))))
    (hcheck : ∀ v : Outside T, check hK l T v.val W.val = 0) : W = 0 := by
  have hW := mem_degreeLT.mp W.val.property
  obtain ⟨Z, ⟨hZ, hWZ⟩, _⟩ := (TraceKernel.trace_kernel hK hT hsize hW).mp
    (fun v hv => (check_eq_zero hK l T v W.val).mp (hcheck ⟨v, hv⟩))
  let Z' : Poly K l := ⟨Z, mem_degreeLT.mpr hZ⟩
  have hA : liftPolynomial T hT Z' = W.val := Subtype.ext hWZ.symm
  obtain ⟨hf, _, ha⟩ := S.lift_readings hT Z'
  rw [hA] at hf ha
  have hcon := LinearMap.mem_ker.mp W.property
  have hfirst : S.polyFirst Z = 0 := hf.symm.trans (congrArg Prod.fst hcon)
  have haux : S.polyAuxiliary Z = 0 := ha.symm.trans (congrArg (fun z => z.2.1) hcon)
  obtain ⟨Z₀, _, _, _, huniq⟩ := htransfer 0
  have hz : Z' = 0 := (huniq Z' haux hfirst).trans (huniq 0 (by
    funext y
    simp [RowSystem.polyAuxiliary]) (by
    funext x
    simp [RowSystem.polyFirst])).symm
  apply Subtype.ext
  apply Subtype.ext
  change W.val.val = 0
  rw [← hA, hz]
  simp [liftPolynomial, TraceKernel.tracePolynomial]

/-- A surjective symbol check has affine hyperplanes for its two fibers. -/
theorem symbolCheck_hyperplanes {m : ℕ} (hK : Fintype.card K = 2 ^ (2 * m)) (v : K)
    (hs : Function.Surjective (symbolCheck hK T v)) (b : Bit) :
    finrank Bit ↥(LinearMap.ker (symbolCheck hK T v)) + 1 = 2 * m ∧
    ∃ z : K, ∀ x : K, symbolCheck hK T v x = b ↔ x - z ∈ LinearMap.ker (symbolCheck hK T v) := by
  letI : Module.Finite Bit K := finiteModuleOfFintype K
  have nK : finrank Bit K = 2 * m := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    simpa only [ZMod.card, hK] using (card_eq_pow_finrank (K := Bit) (V := K)).symm
  have hr := (symbolCheck hK T v).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self, nK, add_comm] at hr
  obtain ⟨z, hz⟩ := hs b
  exact ⟨hr, ⟨z, fun x => by rw [LinearMap.mem_ker, map_sub, hz, sub_eq_zero]⟩⟩

/-- Independent controls using the external trace evaluations. The program coordinates are
indexed by exactly the selected switch addresses, a subset of the chosen external checks. -/
theorem independentControls {m l : ℕ} (hT : T.card = 2 * l) (hsize : 2 * T.card ≤ 2 ^ m)
    (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    (M : (X → F) →ₗ[F] (X → F)) (hdata : ∀ a d, M a (S.site (.inl d)) = 0)
    (htransfer : S.TransferProperty l M) (coordinates : F ≃ₗ[Bit] (Fin m → Bit))
    (π : β ↪ R × Fin m) :
    ∃ (I : Set (Outside T)) (J : Set I) (Φ : (J → Bit) ≃ₗ[Bit] (β → Bit)),
      Nat.card I = (4 * l - Fintype.card D) * m ∧ Nat.card J = Fintype.card β ∧
      (∀ a u, ∃! U : Poly K (3 * l), S.constraints (3 * l) U = (a, 0, 0) ∧
        ∀ i : I, check hK l T i.val.val U = zeroExtend J u i) ∧
      (∀ j : J, Function.Surjective (symbolCheck hK T j.val.val.val)) ∧
      ∀ a u (U : Poly K (3 * l)), S.constraints (3 * l) U = (a, 0, 0) →
        (∀ i : I, check hK l T i.val.val U = zeroExtend J u i) →
        S.readout (3 * l) coordinates π U =
          (fun j => coordinates (M a (S.site (.inr (π j).1))) (π j).2) + Φ u := by
  classical
  letI : Module.Finite Bit K := finiteModuleOfFintype K
  letI : Module.Finite Bit (Poly K (3 * l)) :=
    Module.Finite.equiv ((degreeLTEquiv K (3 * l)).restrictScalars Bit).symm
  letI : Fintype (Outside T) := Fintype.ofFinite _
  let Z := fun a => Classical.choose (htransfer a)
  let base := fun a => liftPolynomial T hT (Z a)
  have hbase (a : X → F) (i : Outside T) : check hK l T i.val (base a) = 0 :=
    lift_checks hK T hT (Z a) i.property
  have baseProps (a : X → F) : S.constraints (3 * l) (base a) = (a, 0, 0) ∧
      S.readout (3 * l) coordinates π (base a) =
        fun j => coordinates (M a (S.site (.inr (π j).1))) (π j).2 := by
    obtain ⟨hf, hc, ha⟩ := S.lift_readings hT (Z a)
    obtain ⟨ha', hf', hc', _⟩ := Classical.choose_spec (htransfer a)
    change S.polyAuxiliary (Z a).val = 0 at ha'
    change S.polyFirst (Z a).val = a at hf'
    change S.polySecond (Z a).val = M a at hc'
    rw [ha'] at ha
    rw [hf'] at hf
    rw [hc'] at hc
    refine ⟨Prod.ext hf (Prod.ext ha ?_), ?_⟩
    · funext d
      change S.data (3 * l) (base a) d = 0
      rw [RowSystem.data_apply, hc, hdata]
    · funext j
      rw [RowSystem.readout_apply, hc]
  obtain ⟨I, J, Φ, hdim, hnumber, huniq, hoffset⟩ := affineControls
    (S.constraints (3 * l)) (fun v : Outside T => check hK l T v.val)
    (S.readout (3 * l) coordinates π) base hbase
    (checks_separate S hT hsize hK M htransfer)
    (S.readout_on_kernel_surj (3 * l) (by omega) coordinates π)
  refine ⟨I, J, Φ, hdim.trans (constraint_ker_dim S hT hF hK), hnumber, ?_, ?_, ?_⟩
  · intro a u
    simpa only [(baseProps a).1] using huniq a u
  · intro j b
    obtain ⟨U, hU, _⟩ := huniq 0 (fun _ => b)
    exact ⟨U.val.eval j.val.val.val, (hU.2 j.val).trans (zeroExtend_on _ j)⟩
  · intro a u U hU hcheck
    simpa only [(baseProps a).1, (baseProps a).2] using
      hoffset a u U ((baseProps a).1.symm ▸ hU) hcheck

#print axioms checks_separate
#print axioms symbolCheck_hyperplanes
#print axioms independentControls

end DG29.TraceControls
