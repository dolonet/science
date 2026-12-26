import Grid.IsolationCounts
import Grid.Shapes
import Mathlib.Data.Fintype.Pi

/-!
# Contributions of exact occupied boxes

All coordinates in a box start at zero. This translates the manuscript's
window by minus one on each axis. We group all nonempty supports by their
representative, then by the size of its coordinate bounding box.
-/

namespace Grid.Differences
open Finset
variable {R : Type} [CommRing R]

section Fibres
variable {G : Type} [AddCommGroup G] [DecidableEq G]

theorem labelled_subsets (X : Finset G) (c : R) :
    c ^ X.card - 1 = ∑ E ∈ subsets X, (c-1) ^ E.card := by
  have hp := prod_add (fun _ : G => c-1) (fun _ => (1:R)) X
  simp only [sub_add_cancel,prod_const,prod_const_one,one_pow,mul_one] at hp
  unfold subsets
  rw [sum_erase_eq_sub (by simp), ← hp,card_empty,pow_zero]

/-- Every support with normalized form U is a translate of U in X,
with a unique translation vector. Y is any larger finite window. -/
theorem weighted_shapes (o : Anchor G) {X Y : Finset G} (h : X ⊆ Y) (c : R) :
    c ^ X.card - 1 =
    ∑ U ∈ shapes o Y, ((fits X U).card : R) * (c-1) ^ U.card := by
  have map : ∀ E ∈ subsets X, o.norm E ∈ shapes o Y := by
    intro E he
    obtain ⟨hne,hs⟩ := mem_subsets.mp he
    exact mem_image.mpr ⟨E,mem_subsets.mpr ⟨hne,hs.trans h⟩,rfl⟩
  rw [labelled_subsets, ← sum_fiberwise_of_maps_to map (fun E => (c-1) ^ E.card)]
  apply sum_congr rfl
  intro U hu
  obtain ⟨hne,hzero,_⟩ := mem_shapes.mp hu
  have hf : (subsets X).filter (fun E => o.norm E = U) = (fits X U).image (shift U) := by
    ext E
    constructor
    · intro he
      obtain ⟨hs,hn⟩ := mem_filter.mp he
      have e : shift U (o.loc E) = E := by rw [← hn]; simp [Anchor.norm]
      exact mem_image.mpr ⟨_,(fits_iff hne).mpr (e.symm ▸ (mem_subsets.mp hs).2),e⟩
    · intro he
      obtain ⟨v,hv,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨mem_subsets.mpr
        ⟨nonempty_shift.mpr hne,(fits_iff hne).mp hv⟩,by rw [o.norm_shift hne]; simp [Anchor.norm,hzero]⟩
  rw [hf,sum_image (fun _ _ _ _ e => o.free hne e)]
  simp [nsmul_eq_mul]

end Fibres

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def box (h : ι → ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => (range (h i)).image (fun n : ℕ => (n : ℤ))

theorem mem_box {h : ι → ℕ} {a : ι → ℤ} :
    a ∈ box h ↔ ∀ i, 0 ≤ a i ∧ a i < (h i : ℤ) := by
  rw [box,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  constructor
  · intro hm
    obtain ⟨n,hn,e⟩ := mem_image.mp hm
    rw [mem_range] at hn
    omega
  · rintro ⟨hl,hh⟩
    have e := Int.toNat_of_nonneg hl
    exact mem_image.mpr ⟨(a i).toNat,mem_range.mpr (by omega),e⟩

theorem box_card (h : ι → ℕ) : (box h).card = ∏ i, h i := by
  rw [box,Fintype.card_piFinset]
  exact prod_congr rfl fun i _ => (card_image_of_injective (range (h i)) (Nat.cast_injective (R:=ℤ))).trans
    (card_range _)

theorem box_mono {x h : ι → ℕ} (le : x ≤ h) : box x ⊆ box h := by
  intro a ha
  apply mem_box.mpr
  intro i
  obtain ⟨lb,ub⟩ := mem_box.mp ha i
  have : x i ≤ h i := le i
  omega

def top (U : Finset (ι → ℤ)) (i : ι) : ℤ :=
  if h : (U.image (fun a => a i)).Nonempty then (U.image (fun a => a i)).max' h else 0

def extent (U : Finset (ι → ℤ)) (i : ι) : ℕ := (top U i).toNat + 1

theorem extrema {U : Finset (ι → ℤ)} (hu : U.Nonempty) (lz : low U = 0) (i : ι) :
    (∃ a ∈ U, a i = 0) ∧ (∃ a ∈ U, a i + 1 = (extent U i : ℤ)) ∧
    ∀ a ∈ U, 0 ≤ a i ∧ a i < (extent U i : ℤ) := by
  obtain ⟨⟨a,ha,lo⟩,allLo⟩ := low_spec hu i
  rw [lz,Pi.zero_apply] at lo allLo
  have ne : (U.image (fun a => a i)).Nonempty := hu.image _
  obtain ⟨b,hb,hi⟩ := mem_image.mp (max'_mem _ ne)
  change b i = _ at hi
  have ub : ∀ x ∈ U, x i ≤ b i := by
    intro x hx
    rw [hi]
    exact le_max' (U.image (fun a => a i)) _ (mem_image_of_mem (fun a => a i) hx)
  have high : top U i = b i := by unfold top; rw [dif_pos ne,hi]
  have nn := allLo b hb
  refine ⟨⟨a,ha,lo⟩,⟨b,hb,?_⟩,?_⟩
  · unfold extent
    rw [high,Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg nn]
  · intro x hx
    have := ub x hx
    refine ⟨allLo _ hx,?_⟩
    unfold extent
    rw [high,Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg nn]
    exact lt_of_le_of_lt this (lt_add_one _)

/-- A normalized support fits exactly at the offsets that leave enough
room for its furthest occupied cell on every axis. -/
theorem box_fits {U : Finset (ι → ℤ)} (hu : U.Nonempty) (lz : low U = 0) (h : ι → ℕ) :
    fits (box h) U = box (fun i => h i + 1 - extent U i) := by
  ext v
  rw [fits_iff hu,mem_box]
  constructor
  · intro hs i
    obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩,_⟩ := extrema hu lz i
    have left := (mem_box.mp (hs (shifted ha v)) i).1
    have right := (mem_box.mp (hs (shifted hb v)) i).2
    rw [Pi.add_apply,ea,zero_add] at left
    rw [Pi.add_apply] at right
    omega
  · intro hv z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    apply mem_box.mpr
    intro i
    obtain ⟨left,right⟩ := (extrema hu lz i).2.2 _ ha
    obtain ⟨lo,hi⟩ := hv i
    rw [Pi.add_apply]
    omega

/-- The nonempty normalized supports whose exact occupied box is h. -/
def spanning (h : ι → ℕ) : Finset (Finset (ι → ℤ)) :=
  (shapes (axes ι) (box h)).filter (fun U => extent U = h)

theorem spanning_fits {h : ι → ℕ} {U : Finset (ι → ℤ)} (hu : U ∈ spanning h) :
    U ⊆ box h := by
  obtain ⟨hs,he⟩ := mem_filter.mp hu
  obtain ⟨hn,hl,_⟩ := mem_shapes.mp hs
  intro x hx
  rw [← he]
  exact mem_box.mpr fun i => (extrema hn hl i).2.2 _ hx


def H (c : R) (h : ι → ℕ) : R :=
  ∑ U ∈ spanning h, (c-1) ^ U.card

def Gcount (h : ι → ℕ) : ℕ :=
  ∑ U ∈ spanning h, 2 ^ ((box h).card - U.card)

/-- The finite difference identity, including evaluation at nonintegral c.
The sum over supports uses the polynomial weight of the manuscript. -/
theorem proposition11 (c : R) (h : ι → ℕ) (pos : ∀ i, 0 < h i) :
    passes univ.toList (fun x => c ^ (∏ i, x i) - 1) h = H c h := by
  let D := shapes (axes ι) (box h)
  let S := insert h (D.image extent)
  let f := fun t => ∑ U ∈ D.filter (fun U => extent U = t), (c-1) ^ U.card
  have sp : ∀ t ∈ S, ∀ i, 0 < t i := by
    intro t ht i
    rcases mem_insert.mp ht with rfl|ht
    · exact pos i
    · obtain ⟨U,_,rfl⟩ := mem_image.mp ht
      exact Nat.succ_pos _
  change _ = f h
  apply invert S f _ sp h (mem_insert_self _ _)
  intro x hx
  have map : ∀ U ∈ D, extent U ∈ S :=
    fun U hu => mem_insert_of_mem (mem_image_of_mem extent hu)
  rw [← box_card, weighted_shapes (axes ι) (box_mono hx),
    ← sum_fiberwise_of_maps_to map (fun U => ((fits (box x) U).card : R) * (c-1)^U.card)]
  apply sum_congr rfl
  intro t _ht
  dsimp only [f]
  rw [mul_sum]
  apply sum_congr rfl
  intro U hu
  obtain ⟨hs,he⟩ := mem_filter.mp hu
  obtain ⟨hn,hl,_⟩ := mem_shapes.mp hs
  rw [box_fits hn hl,box_card,Nat.cast_prod,he]
  rfl

theorem scale_term (b m : ℕ) (hm : m ≤ b) :
    (2:ℚ)^b * ((3:ℚ)/2-1)^m = (2:ℚ)^(b-m) := by
  have h : (3:ℚ)/2-1 = 2⁻¹ := by norm_num
  rw [h,inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity)]
  rw [← pow_add,Nat.sub_add_cancel hm]

/-- The factor 2 to the volume changes each spanning black support's
weight to the exact number of white/free choices on its complement. -/
theorem proposition11_black (h : ι → ℕ) :
    (Gcount h : ℚ) = (2:ℚ) ^ (∏ i, h i) * H (3/2 : ℚ) h := by
  unfold Gcount H
  rw [← box_card,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro U hu
  rw [Nat.cast_pow,Nat.cast_ofNat,scale_term _ _ (card_le_card (spanning_fits hu))]

end Grid.Differences

