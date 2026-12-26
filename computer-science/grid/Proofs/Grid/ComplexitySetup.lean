import Grid.ComplexitySetupChecks

/-! # Appendix A. Charging normalization, validation and mask compilation

A block visit reads a point, moves a point, compares a pair, or updates a
coordinate minimum or maximum. Each loop has a sentinel for the end of
the list. The counts cover scans that run to completion even on failure.
A packed address can be decoded one coordinate at a time by scanning
the retained side lengths. We allow a fresh scan for each coordinate.
-/

namespace Grid.Recognition.Setup
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n a : ι → ℤ}
variable {X A B T : Finset (ι → ℤ)} {L H : Finset (Finset (ι → ℤ))}

theorem compressed_volume (ha : a ∈ screen n) :
    volume a = ∏ i ∈ active n, (a i).toNat := by
  symm
  apply prod_subset (subset_univ _)
  intro i _ hi
  have hh := mem_screen.mp ha i
  have h : ¬2 ≤ n i := fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩)
  rw [show a i = 1 from by omega]
  rfl

theorem sizes_compressed (hv : Valid (screen n) A B T) (hn : low (A ∪ B) = 0) :
    let D := A ∪ B
    volume (sides D) = (∏ i ∈ active n, (sides D i).toNat) ∧
    volume (n - sides D + 1) = ∏ i ∈ active n, ((n - sides D + 1) i).toNat := by
  have hd : A ∪ B ∈ shapes (axes ι) (screen n) :=
    mem_shapes.mpr ⟨hv.mask,hn,hv.active.mono hv.allowed⟩
  have hh := shape_bounds hd
  refine ⟨compressed_volume hh,compressed_volume (mem_screen.mpr ?_)⟩
  intro i
  have := mem_screen.mp hh i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply]
  omega

def slots {α : Type} (U : Finset α) := U.card+1

/-- Scan all cells in the list of supports, including each list terminator. -/
def load (L : Finset (Finset (ι → ℤ))) := (∑ E ∈ L, slots E) + 1

/-- Form the minima of the supports, coalesce equal origins by pairwise
comparison, take their minimum, locate one sample and translate it. -/
noncomputable def align (L : Finset (Finset (ι → ℤ))) :=
  load L + slots L * slots L + slots L + 2 * slots (sample L)

/-- Merge the two colours for their common minimum and move the two
supports. The origins of the chosen list are already available. -/
noncomputable def form (L H : Finset (Finset (ι → ℤ))) (A B T : Finset (ι → ℤ)) :=
  align L + align H + slots A * slots B + 2*(slots A + slots B) + 3*slots T

/-- Each translation test is checked in both directions. Each set equality
uses both inclusion scans. -/
def pairWork (A T : Finset (ι → ℤ)) (L : Finset (Finset (ι → ℤ))) :=
  4 * (slots T * slots A) * load L

/-- Disjointness uses all cross pairs. For each shift and each prescribed
cell a scan of X suffices for feasibility. The remaining scans compute
the two mask extrema and the two products in the size test. -/
def validation (X A B T : Finset (ι → ℤ)) (L H : Finset (Finset (ι → ℤ))) :=
  slots A * slots B + slots T * (slots A + slots B) * slots X +
    2 * (slots A + slots B) + 2 + pairWork A T L + pairWork B T H

/-- For each screen location and start, inspect every white requirement
for the true bit and every black requirement for the false bit. -/
def compilation (X A B T : Finset (ι → ℤ)) :=
  slots X * slots T * (slots A + slots B)

theorem load_bound (hl : L.card ≤ X.card) (hs : ∀ F ∈ L, F ⊆ X) :
    load L ≤ slots X ^ 2 := by
  have h : (∑ E ∈ L, slots E) ≤ ∑ _ ∈ L, slots X :=
    sum_le_sum (fun E he => Nat.add_le_add_right (card_le_card (hs E he)) 1)
  rw [sum_const,smul_eq_mul] at h
  have hc := h.trans (Nat.mul_le_mul_right _ hl)
  unfold load
  rw [pow_two]
  unfold slots at hc ⊢
  rw [Nat.add_mul,one_mul]
  omega

theorem align_bound (hl : L.card ≤ X.card) (hs : ∀ F ∈ L, F ⊆ X) :
    align L ≤ 5*slots X^2 := by
  have hb : slots (sample L) ≤ slots X := by
    by_cases h : L.Nonempty
    · exact Nat.add_le_add_right (card_le_card (hs _ (sample_mem h))) 1
    · simp [sample,h,slots]
  have h : slots L ≤ slots X := Nat.add_le_add_right hl _
  have hs2 : slots X ≤ slots X^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hc := Nat.mul_le_mul h h
  have hd := load_bound hl hs
  rw [← pow_two,← pow_two] at hc
  unfold align
  rw [← pow_two]
  omega

theorem blocks_bound (hl : L.card ≤ X.card) (hh : H.card ≤ X.card)
    (hL : ∀ F ∈ L, F ⊆ X) (hH : ∀ F ∈ H, F ⊆ X)
    (ha : A.card ≤ X.card) (hb : B.card ≤ X.card) (ht : T.card ≤ X.card) :
    form L H A B T + validation X A B T L H + compilation X A B T ≤ 50*slots X^4 := by
  have h1 : slots A ≤ slots X := Nat.add_le_add_right ha _
  have h2 : slots B ≤ slots X := Nat.add_le_add_right hb _
  have h3 : slots T ≤ slots X := Nat.add_le_add_right ht _
  have h4 : 1 ≤ slots X := Nat.succ_pos _
  have h5 : slots A + slots B ≤ 2*slots X := by omega
  have hp : slots A*slots B ≤ slots X^2 := by rw [pow_two]; exact Nat.mul_le_mul h1 h2
  have hv : slots T * (slots A+slots B) * slots X ≤ 2*slots X^3 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul h3 h5)).trans (by ring_nf; exact le_rfl)
  have hcmp : compilation X A B T ≤ 2*slots X^3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h5).trans (by ring_nf; exact le_rfl)
  have pairs (U : Finset (ι → ℤ)) (R : Finset (Finset (ι → ℤ)))
      (hu : slots U ≤ slots X) (hr : load R ≤ slots X^2) :
      pairWork U T R ≤ 4*slots X^4 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.mul_le_mul h3 hu)) hr).trans
      (by ring_nf; exact le_rfl)
  have pl := pairs A L h1 (load_bound hl hL)
  have ph := pairs B H h2 (load_bound hh hH)
  have al := align_bound hl hL
  have ah := align_bound hh hH
  have h12 : slots X ≤ slots X^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ h4
  have h23 : slots X^2 ≤ slots X^3 := Nat.pow_le_pow_right h4 (by decide)
  have h34 : slots X^3 ≤ slots X^4 := Nat.pow_le_pow_right h4 (by decide)
  unfold form validation
  omega

/-- Coordinate visits for the three phases, after the initial dimension pass. -/
noncomputable def meter (n : ι → ℤ) (L H : Finset (Finset (ι → ℤ))) :=
  let (A,B,T) := recover (axes ι) L H
  let X := screen n
  (form L H A B T + validation X A B T L H + compilation X A B T) * slots (coords n)^2

theorem meter_bound (hx : (screen n).Nonempty)
    (hl : L.card ≤ (screen n).card) (hh : H.card ≤ (screen n).card)
    (hL : ∀ F ∈ L, F ⊆ screen n) (hH : ∀ F ∈ H, F ⊆ screen n) :
    meter n L H ≤ 50 * slots (screen n)^6 := by
  have hr := recover_size L H _ hl hh hL hH
  unfold meter
  generalize recover (axes ι) L H = c at hr ⊢
  obtain ⟨A,B,T⟩ := c
  have hb := blocks_bound hl hh hL hH hr.1 hr.2.1 hr.2.2
  have hc : slots (coords n) ≤ slots (screen n) := Nat.add_le_add_right (coords_size hx) _
  exact (Nat.mul_le_mul hb (Nat.pow_le_pow_left hc 2)).trans (by ring_nf; exact le_rfl)

end Grid.Recognition.Setup

