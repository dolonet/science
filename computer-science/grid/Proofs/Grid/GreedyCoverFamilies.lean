import Grid.GreedyCoverCore
import Grid.Shapes

namespace Grid.GreedyCover
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X D E : Finset G}

noncomputable def ruleTables (X : Finset G) (full : Bool) :=
  if full then fullSearches X else searches X

/-- Generate tables by placing a nonempty mask in the window, choosing its
colours and choosing a nonempty set of feasible starts. -/
noncomputable def placedTables (X : Finset G) (full : Bool) :=
  (subsets X).biUnion (fun D => byMask X D full)

/-- The number of placed descriptions before equal tables are identified. -/
def placedCount (X : Finset G) (full : Bool) : ℕ :=
  ∑ D ∈ subsets X, D.powerset.card * (choices X D full).card

/-- It suffices to try the image of one prescribed cell to find every feasible start. -/
theorem fits_one_cell (ha : E.Nonempty) {a : G} (hma : a ∈ E) :
    fits X E = (X.image (· - a)).filter (fun v => shift E v ⊆ X) := by
  ext v
  rw [fits_iff ha, mem_filter]
  constructor
  · intro hm
    exact ⟨mem_image.mpr ⟨a + v, hm (shifted hma v), by simp [add_comm]⟩, hm⟩
  · exact And.right

theorem feasible_shift_count (hD : D.Nonempty) : (fits X D).card ≤ X.card := by
  obtain ⟨a, ha⟩ := hD
  rw [fits_one_cell ⟨a, ha⟩ ha]
  exact (card_filter_le _ _).trans card_image_le

theorem placed_tables_eq_rules (X : Finset G) (b : Bool) : placedTables X b = ruleTables X b := by
  ext f
  rw [ruleTables, mem_family, placedTables, mem_biUnion]
  constructor
  · rintro ⟨D, hD, hf⟩
    obtain ⟨⟨A, T⟩, hm, rfl⟩ := mem_image.mp hf
    obtain ⟨ha, ht⟩ := mem_product.mp hm
    obtain ⟨hd, hdX⟩ := mem_subsets.mp hD
    have hu := union_sdiff_of_subset (mem_powerset.mp ha)
    have hfits : (fits X D).Nonempty :=
      ⟨0, (fits_iff hd).mpr (by simpa using hdX)⟩
    have hT : T.Nonempty ∧ T ⊆ fits X D := by
      cases b
      · exact mem_subsets.mp ht
      · have eq : T = fits X D := mem_singleton.mp ht
        rw [eq]
        exact ⟨hfits, Subset.rfl⟩
    refine ⟨A, D \ A, T, ⟨disjoint_sdiff, hu.symm ▸ hd, hT.1, ?_⟩, rfl, ?_⟩
    · intro v hv
      rw [hu]
      exact (fits_iff hd).mp (hT.2 hv)
    · intro eq
      subst b
      rw [hu]
      exact mem_singleton.mp ht
  · rintro ⟨A, B, T, hv, rfl, hb⟩
    obtain ⟨u, hu⟩ := hv.active
    let L := shift A u
    let R := shift B u
    let S := shift T (-u)
    have k : Valid X L R S := hv.rebase u
    have hD : L ∪ R ∈ subsets X := mem_subsets.mpr ⟨k.mask, by
      rw [← shift_union]
      exact hv.fits u hu⟩
    have hm : S ∈ choices X (L ∪ R) b := by
      cases b
      · exact mem_subsets.mpr ⟨k.active, k.allowed⟩
      · apply mem_singleton.mpr
        change shift T (-u) = fits X (shift A u ∪ shift B u)
        rw [← shift_union, fits_shift hv.mask, hb rfl]
    have hR : (L ∪ R) \ L = R := by
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · exact fun h => h.1.resolve_left h.2
      · exact fun h => ⟨Or.inr h, fun hL => disjoint_left.mp k.sep hL h⟩
    refine ⟨L ∪ R, hD, mem_image.mpr
      ⟨(L, S), mem_product.mpr ⟨mem_powerset.mpr (subset_union_left ..), hm⟩, ?_⟩⟩
    change table X L ((L ∪ R) \ L) S = table X A B T
    rw [hR]
    exact rebase_table X A B T u

theorem rule_card_le_placed_count (X : Finset G) (b : Bool) :
    (ruleTables X b).card ≤ placedCount X b := by
  rw [← placed_tables_eq_rules]
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro D _
  change (byMask X D b).card ≤ _
  unfold byMask
  exact card_image_le.trans_eq (card_product ..)

theorem nonempty_colour_count (X : Finset G) :
    ∑ D ∈ subsets X, 2 ^ D.card = 3 ^ X.card - 1 := by
  have hall : ∑ D ∈ X.powerset, 2 ^ D.card = 3 ^ X.card := by
    simpa using sum_pow_mul_eq_add_pow (2 : ℕ) 1 X
  have h := sum_erase_add X.powerset (fun D => 2 ^ D.card) (empty_mem_powerset X)
  rw [hall] at h
  simp only [card_empty, pow_zero] at h
  unfold subsets
  omega

theorem placed_count_lt (X : Finset G) (b : Bool) : placedCount X b < 6 ^ X.card := by
  have bnd : placedCount X b ≤ (3 ^ X.card - 1) * 2 ^ X.card := by
    unfold placedCount
    rw [← nonempty_colour_count, sum_mul]
    apply sum_le_sum
    intro D hD
    rw [card_powerset]
    apply Nat.mul_le_mul_left
    cases b
    · simp only [choices, if_false, card_subsets]
      have h := feasible_shift_count (X := X) (mem_subsets.mp hD).1
      exact (Nat.sub_le ..).trans (pow_le_pow_right (by decide) h)
    · simpa only [choices, if_true, card_singleton] using Nat.one_le_two_pow
  have h3 : 0 < (3 : ℕ) ^ X.card := pow_pos (by decide) _
  have lt := Nat.mul_lt_mul_of_pos_right (show (3 : ℕ) ^ X.card - 1 < 3 ^ X.card by omega)
    (pow_pos (by decide : 0 < (2 : ℕ)) X.card)
  exact (bnd.trans_lt lt).trans_eq (by rw [← mul_pow, show (3 : ℕ) * 2 = 6 by decide])

theorem rule_count_lt (X : Finset G) (b : Bool) : (ruleTables X b).card < 6 ^ X.card :=
  (rule_card_le_placed_count X b).trans_lt (placed_count_lt X b)

theorem singleton_rule (o : Anchor G) (hX : X.Nonempty) (hE : E ⊆ X) (b : Bool) :
    ({E} : Finset (Finset G)) ∈ ruleTables X b := by
  have hu : E ∪ (X \ E) = X := union_sdiff_of_subset hE
  have fits_one : fits X X = {0} := by
    ext z
    rw [fits_iff hX, mem_singleton]
    constructor
    · intro h
      have eq := eq_of_subset_of_card_le h (by simp)
      exact o.free hX (eq.trans (shift_zero X).symm)
    · rintro rfl
      simp
  have hv : Valid X E (X \ E) {0} := by
    refine ⟨disjoint_sdiff, hu.symm ▸ hX, singleton_nonempty _, ?_⟩
    intro u hu'
    have e : u = 0 := mem_singleton.mp hu'
    simp [e, hu]
  have he : table X E (X \ E) {0} = {E} := by
    ext F
    simp only [mem_table, Search, mem_singleton]
    constructor
    · rintro ⟨hF, u, rfl, hM⟩
      have hm : E ⊆ F ∧ Disjoint (X \ E) F := by simpa [Matches] using hM
      exact Subset.antisymm (fun x hx => by
        by_contra no
        exact disjoint_left.mp hm.2 (mem_sdiff.mpr ⟨hF hx, no⟩) hx) hm.1
    · rintro rfl
      exact ⟨hE, 0, rfl, by simpa [Matches] using disjoint_sdiff.symm⟩
  exact (mem_family b).mpr ⟨E, X \ E, {0}, hv, he.symm, fun _ => by rw [hu, fits_one]⟩

end Grid.GreedyCover
