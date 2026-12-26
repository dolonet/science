import Grid.RectWhiteCount

namespace Grid.White
open Finset
variable {d : ℕ} {n p : Fin d → ℤ}

private theorem normalize_product (hn : ∀ i, 1 ≤ n i) (hp : ∀ i, p i ∣ n i) :
    low (productMask n p) = 0 ∧ high (productMask n p) = n - p := by
  have hnP (i : Fin d) : p i ≤ n i := Int.le_of_dvd (by have := hn i; omega) (hp i)
  have hz : (0 : Fin d → ℤ) ∈ productMask n p := mem_productMask.mpr fun i => by
    simp only [Pi.zero_apply]
    have := hnP i
    exact ⟨le_rfl, by omega, dvd_zero _⟩
  have he : n - p ∈ productMask n p := mem_productMask.mpr fun i => by
    simp only [Pi.sub_apply]
    have := hnP i
    exact ⟨by omega, le_rfl, dvd_sub (hp i) (dvd_refl _)⟩
  have hne : (productMask n p).Nonempty := ⟨0, hz⟩
  constructor
  · funext i
    obtain ⟨a, ha, e⟩ := (low_spec hne i).1
    have hu := (low_spec hne i).2 0 hz
    have hl := (mem_productMask.mp ha i).1
    change low (productMask n p) i = 0
    simp only [Pi.zero_apply] at hu
    omega
  · funext i
    obtain ⟨a, ha, e⟩ := (high_spec hne i).1
    have hl := (high_spec hne i).2 _ he
    have hu := (mem_productMask.mp ha i).2.1
    simp only [Pi.sub_apply] at hl ⊢
    omega

private abbrev InAxes (J : Finset (Fin d)) := {i : Fin d // i ∈ J}
private abbrev OutAxes (J : Finset (Fin d)) := {i : Fin d // i ∉ J}

private def combinePeriods (n : Fin d → ℤ) (J : Finset (Fin d)) (q : OutAxes J → ℤ) :
    Fin d → ℤ := fun i => if hi : i ∈ J then n i else q ⟨i, hi⟩

private def properPeriods (n : Fin d → ℤ) (J : Finset (Fin d)) :=
  Fintype.piFinset fun i : OutAxes J => properDivisors (n i)

private def sideLengths (n : Fin d → ℤ) (J : Finset (Fin d)) :=
  selectedLengths n (fun i => i ∈ J)

private noncomputable def axisParameters (n : Fin d → ℤ) (J : Finset (Fin d)) :=
  properPeriods n J ×ˢ faceCovers (sideLengths n J)

private noncomputable def parameterTable (n : Fin d → ℤ) (J : Finset (Fin d))
    (a : (OutAxes J → ℤ) × Finset (InAxes J → ℤ)) : Finset (Finset (Fin d → ℤ)) :=
  let p := combinePeriods n J a.1
  table (screen n) ∅ (productMask n p) (selectedLift p (fun i => i ∈ J) a.2)

private noncomputable def tablesWithFlatAxes (n : Fin d → ℤ) (J : Finset (Fin d)) :=
  (axisParameters n J).image (parameterTable n J)

private theorem parameters_periods (hn : ∀ i, 1 ≤ n i) {J : Finset (Fin d)} {q : OutAxes J → ℤ}
    (hq : q ∈ properPeriods n J) :
    (∀ i, 1 ≤ combinePeriods n J q i) ∧ (∀ i, combinePeriods n J q i ∣ n i) ∧
      (∀ i, i ∈ J ↔ combinePeriods n J q i = n i) := by
  have hq' := Fintype.mem_piFinset.mp hq
  have hsplit (i : Fin d) : 1 ≤ combinePeriods n J q i ∧ combinePeriods n J q i ∣ n i ∧
      (i ∈ J ↔ combinePeriods n J q i = n i) := by
    by_cases hi : i ∈ J
    · simp [combinePeriods, hi, hn i]
    · have hq_i := mem_properDivisors.mp (hq' ⟨i, hi⟩)
      simp [combinePeriods, hi, hq_i.1, hq_i.2.2, hq_i.2.1.ne]
  exact ⟨fun i => (hsplit i).1, fun i => (hsplit i).2.1, fun i => (hsplit i).2.2⟩

private theorem parameter_starts (hn : ∀ i, 1 ≤ n i)
    {J : Finset (Fin d)} {a : (OutAxes J → ℤ) × Finset (InAxes J → ℤ)}
    (ha : a ∈ axisParameters n J) :
    ProductStarts n (combinePeriods n J a.1)
      (selectedLift (combinePeriods n J a.1) (fun i => i ∈ J) a.2) := by
  have hx := mem_product.mp ha
  obtain ⟨hp, hd, he⟩ := parameters_periods hn hx.1
  exact (product_starts_iff_selected _ he).mpr ⟨hp, hd, a.2, mem_faceCovers.mp hx.2, rfl⟩

private theorem tables_eq_union (hn : ∀ i, 1 ≤ n i) :
    invariantWhiteTables (screen n) =
      (univ : Finset (Fin d)).powerset.biUnion (tablesWithFlatAxes n) := by
  classical
  ext f
  rw [mem_invariantWhiteTables, mem_biUnion]
  constructor
  · rintro ⟨B, T, hv, hnorm, hi, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (theorem7_fibres hn hv hnorm).mp hi
    let J := (univ : Finset (Fin d)).filter (fun i => p i = n i)
    have hJ (i : Fin d) : i ∈ J ↔ p i = n i := by simp [J]
    let q : OutAxes J → ℤ := fun i => p i
    have hq : q ∈ properPeriods n J := by
      apply Fintype.mem_piFinset.mpr
      intro i
      apply mem_properDivisors.mpr
      have hle := Int.le_of_dvd (show 0 < n i by have := hn i; omega) (hp.divides i)
      have hne : p i ≠ n i := fun e => i.2 ((hJ i).mpr e)
      exact ⟨hp.positive i, lt_of_le_of_ne hle hne, hp.divides i⟩
    have combine : combinePeriods n J q = p := by
      funext i
      by_cases h : i ∈ J
      · simp [combinePeriods, h, (hJ i).mp h]
      · simp [combinePeriods, h, q]
    obtain ⟨_, _, S, hS, hT⟩ := (product_starts_iff_selected _ hJ).mp hp
    refine ⟨J, mem_powerset.mpr (subset_univ _), mem_image.mpr
      ⟨(q, S), mem_product.mpr ⟨hq, mem_faceCovers.mpr hS⟩, ?_⟩⟩
    simp [parameterTable, combine, hT]
  · rintro ⟨J, _, hf⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hf
    let h := parameter_starts hn ha
    exact ⟨_, _, product_valid hn h, (normalize_product hn h.divides).1, product_stable h, rfl⟩

private theorem period_start_recovery (hn : ∀ i, 1 ≤ n i)
    {q : Fin d → ℤ} {T U : Finset (Fin d → ℤ)}
    (hp : ProductStarts n p T) (hq : ProductStarts n q U)
    (he : table (screen n) ∅ (productMask n p) T = table (screen n) ∅ (productMask n q) U) :
    p = q ∧ T = U := by
  obtain ⟨hlp, hhp⟩ := normalize_product hn hp.divides
  obtain ⟨hlq, hhq⟩ := normalize_product hn hq.divides
  obtain ⟨_, hB, hT⟩ := theorem1_recovery (axes (Fin d)) (product_valid hn hp)
    (product_valid hn hq) (by simpa using hlp) (by simpa using hlq)
    (congrArg Lower he) (congrArg (Upper (screen n)) he)
  have heq := congrArg high hB
  rw [hhp, hhq] at heq
  refine ⟨funext fun i => ?_, hT⟩
  have hi := congrFun heq i
  simp only [Pi.sub_apply] at hi
  omega

private theorem parameter_injective (hn : ∀ i, 1 ≤ n i) (J : Finset (Fin d)) :
    Set.InjOn (parameterTable n J) (axisParameters n J) := by
  intro a ha b hb he
  have hA := mem_product.mp ha
  have hB := mem_product.mp hb
  obtain ⟨eP, eT⟩ := period_start_recovery hn (parameter_starts hn ha) (parameter_starts hn hb) he
  obtain ⟨hpa, _, hja⟩ := parameters_periods hn hA.1
  obtain ⟨hpb, _, hjb⟩ := parameters_periods hn hB.1
  obtain ⟨_, hSa, _⟩ := mem_faceCovers.mp hA.2
  obtain ⟨_, hSb, _⟩ := mem_faceCovers.mp hB.2
  apply Prod.ext
  · funext i
    simpa [combinePeriods, i.2] using congrFun eP i.1
  · have e := congrArg (fun U => U.image (selectedProject (fun i => i ∈ J))) eT
    dsimp only at e
    rwa [selected_lift_image hja hpa hSa, selected_lift_image hjb hpb hSb] at e

private theorem axes_disjoint (hn : ∀ i, 1 ≤ n i) {J K : Finset (Fin d)} (hne : J ≠ K) :
    Disjoint (tablesWithFlatAxes n J) (tablesWithFlatAxes n K) := by
  apply disjoint_left.mpr
  intro f hJ hK
  obtain ⟨a, ha, eA⟩ := mem_image.mp hJ
  obtain ⟨b, hb, eB⟩ := mem_image.mp hK
  obtain ⟨eP, _⟩ := period_start_recovery hn (parameter_starts hn ha) (parameter_starts hn hb)
    (eA.trans eB.symm)
  apply hne
  ext i
  rw [(parameters_periods hn (mem_product.mp ha).1).2.2 i,
    (parameters_periods hn (mem_product.mp hb).1).2.2 i, eP]

/-- The divisor sum in Section 5, counting distinct truth tables on the rectangle. -/
theorem rectangular_white_count (hn : ∀ i, 1 ≤ n i) :
    (invariantWhiteTables (screen n)).card =
      ∑ J ∈ (univ : Finset (Fin d)).powerset,
        H 2 (selectedLengths n (fun i => i ∈ J)) *
          ∏ i ∈ univ \ J, (divisorCount (n i) - 1) := by
  classical
  rw [tables_eq_union hn, card_biUnion]
  · apply sum_congr rfl
    intro J _
    rw [tablesWithFlatAxes, card_image_iff.mpr (parameter_injective hn J),
      axisParameters, card_product, card_faceCovers, mul_comm, properPeriods, Fintype.card_piFinset]
    change H 2 (sideLengths n J) * (∏ i : OutAxes J, (properDivisors (n i)).card) =
      H 2 (sideLengths n J) * ∏ i ∈ univ \ J, (divisorCount (n i) - 1)
    congr 1
    simp_rw [card_properDivisors (hn _)]
    symm
    exact prod_subtype _ (by simp) _
  · intro J _ K _ hne
    exact axes_disjoint hn hne

end Grid.White
