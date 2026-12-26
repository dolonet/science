import Grid.RectReaderPoints
import Grid.DirectGuard

/-! Check rectangularity by rescanning the decoded coordinates. The
positive distinct points inside the box of their maxima fill the box
exactly when its volume is the listed number of cells. -/
namespace Grid.RectReader
open Finset ScanDigits BookTape
open Physical.Direct (scanAll all_spec)

def maxLoop (sample : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,a => a
  | k+1,a => maxLoop sample k (max a (sample k))

theorem maxLoop_le (sample : ℕ → ℕ) (k a u : ℕ) :
    maxLoop sample k a ≤ u ↔ a ≤ u ∧ ∀ j < k, sample j ≤ u := by
  induction k generalizing a with
  | zero => simp [maxLoop]
  | succ k ih =>
    rw [maxLoop,ih,max_le_iff]
    constructor
    · rintro ⟨⟨ha,hk⟩,ht⟩
      exact ⟨ha,fun j hj => if e : j = k then e ▸ hk else ht j (by omega)⟩
    · rintro ⟨ha,ht⟩
      exact ⟨⟨ha,ht k (by omega)⟩,fun j hj => ht j (by omega)⟩

def axisMaximum (h : Layout) (bits : List Bool) (i : ℕ) :=
  maxLoop (fun j => pointValue h bits j i) h.cells 0

theorem point_le_maximum (h : Layout) (bits : List Bool) (i r : ℕ) (hr : r < h.cells) :
    pointValue h bits r i ≤ axisMaximum h bits i :=
  ((maxLoop_le _ _ _ _).mp (Nat.le_refl (axisMaximum h bits i))).2 r hr

def productFits (sample : ℕ → ℕ) (cap : ℕ) : ℕ → ℕ → Option ℕ
  | 0,a => if a ≤ cap then some a else none
  | k+1,a =>
    let b := a * sample k
    if b ≤ cap then productFits sample cap k b else none

theorem productFits_eq (sample : ℕ → ℕ) (cap k a : ℕ) (hp : ∀ i < k, 0 < sample i) :
    productFits sample cap k a =
      if a*(∏ i ∈ range k, sample i) ≤ cap then some (a*(∏ i ∈ range k, sample i)) else none := by
  induction k generalizing a with
  | zero => simp [productFits]
  | succ k ih =>
    rw [productFits,prod_range_succ,show a*((∏ i ∈ range k, sample i)*sample k) =
      a*sample k*(∏ i ∈ range k, sample i) by ac_rfl]
    by_cases h : a*sample k ≤ cap
    · rw [if_pos h,ih _ (fun i hi => hp i (by omega))]
    · have hpos : 0 < ∏ i ∈ range k, sample i := prod_pos (fun i hi => hp i (by
        have := mem_range.mp hi
        omega))
      have hn : ¬ a*sample k*(∏ i ∈ range k, sample i) ≤ cap := fun hh =>
        h ((Nat.le_mul_of_pos_right _ hpos).trans hh)
      rw [if_neg h,if_neg hn]

def positivePoints (h : Layout) (bits : List Bool) : Bool :=
  scanAll (fun r => scanAll (fun i => decide (0 < pointValue h bits r i)) h.dimension) h.cells

theorem positivePoints_spec (h : Layout) (bits : List Bool) :
    positivePoints h bits = true ↔ ∀ (r : Fin h.cells) (i : Fin h.dimension), 0 < decodedPoints h bits r i := by
  simp only [positivePoints,all_spec,decide_eq_true_eq,decodedPoints,Int.ofNat_pos]
  exact ⟨fun H r i => Int.ofNat_pos.mpr (H r.val r.isLt i.val i.isLt),
    fun H r hr i hi => Int.ofNat_pos.mp (H ⟨r,hr⟩ ⟨i,hi⟩)⟩

def pointDistinct (h : Layout) (bits : List Bool) : Bool :=
  scanAll (fun r => scanAll (fun j =>
    !(scanAll (fun i => decide (pointValue h bits r i = pointValue h bits j i)) h.dimension)) r) h.cells

theorem pointDistinct_spec (h : Layout) (bits : List Bool) :
    pointDistinct h bits = true ↔ Function.Injective (decodedPoints h bits) := by
  have eq (r j : Fin h.cells) :
      (scanAll (fun i => decide (pointValue h bits r.val i = pointValue h bits j.val i)) h.dimension) = true
        ↔ decodedPoints h bits r = decodedPoints h bits j := by
    rw [all_spec]
    simp only [decide_eq_true_eq]
    exact ⟨fun H => funext (fun i => congrArg Int.ofNat (H i.val i.isLt)),
      fun H i hi => Int.ofNat.inj (congrFun H ⟨i,hi⟩)⟩
  simp only [pointDistinct,all_spec,Bool.not_eq_true]
  constructor
  · intro H r j same
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl|hl
    · have hz := H j.val j.isLt r.val hl
      rw [(eq j r).mpr same.symm] at hz
      contradiction
    · have hz := H r.val r.isLt j.val hl
      rw [(eq r j).mpr same] at hz
      contradiction
  · intro H r hr j hj
    cases he : scanAll (fun i => decide (pointValue h bits r i = pointValue h bits j i)) h.dimension with
    | false => rfl
    | true =>
      have hbad := congrArg Fin.val (H ((eq ⟨r,hr⟩ ⟨j,hj.trans hr⟩).mp he))
      change r = j at hbad
      exact False.elim (ne_of_gt hj hbad)

def rectangleSides (h : Layout) (bits : List Bool) : Fin h.dimension → ℤ :=
  fun i => Int.ofNat (axisMaximum h bits i.val)

def rectangleOK (h : Layout) (bits : List Bool) : Bool :=
  positivePoints h bits && pointDistinct h bits &&
    decide (productFits (axisMaximum h bits) h.cells h.dimension 1 = some h.cells)

private theorem sides_pos (h : Layout) (bits : List Bool) (hm : 0 < h.cells)
    (hp : positivePoints h bits = true) : ∀ j < h.dimension, 0 < axisMaximum h bits j := by
  intro j hj
  have hh := (positivePoints_spec h bits).mp hp ⟨0,hm⟩ ⟨j,hj⟩
  exact (Int.ofNat_pos.mp hh).trans_le (point_le_maximum h bits j 0 hm)

private theorem sides_volume (h : Layout) (bits : List Bool) :
    volume (rectangleSides h bits) = ∏ j ∈ range h.dimension, axisMaximum h bits j := by
  unfold volume rectangleSides
  exact Fin.prod_univ_eq_prod_range (axisMaximum h bits) h.dimension

theorem rectangle_sound (h : Layout) (bits : List Bool) (hm : 0 < h.cells)
    (hv : rectangleOK h bits = true) :
    let n := rectangleSides h bits
    (∀ i, 1 ≤ n i) ∧ (screen n).card = h.cells ∧
      Function.Injective (decodedPoints h bits) ∧ ∀ r, decodedPoints h bits r ∈ screen n := by
  simp only [rectangleOK,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨hp,hi⟩,hv⟩ := hv
  have hpos := sides_pos h bits hm hp
  rw [productFits_eq _ _ _ _ hpos,one_mul] at hv
  split at hv
  · refine ⟨fun i => Int.ofNat_le.mpr (hpos i.val i.isLt),?_,
      (pointDistinct_spec h bits).mp hi,?_⟩
    · rw [screen_card,sides_volume,Option.some.inj hv]
    · intro r
      apply mem_screen.mpr
      intro i
      exact ⟨(positivePoints_spec h bits).mp hp r i,
        Int.ofNat_le.mpr (point_le_maximum h bits i.val r.val r.isLt)⟩
  · contradiction

theorem rectangle_complete (h : Layout) (bits : List Bool) (hm : 0 < h.cells)
    (n : Fin h.dimension → ℤ) (hn : ∀ i, 1 ≤ n i) (hc : (screen n).card = h.cells)
    (hi : Function.Injective (decodedPoints h bits))
    (he : ∀ r, decodedPoints h bits r ∈ screen n)
    (hf : ∀ x ∈ screen n, ∃ r, decodedPoints h bits r = x) : rectangleOK h bits = true := by
  have hp := (positivePoints_spec h bits).mpr fun r i => (mem_screen.mp (he r) i).1
  have hpos := sides_pos h bits hm hp
  have H (i : Fin h.dimension) : axisMaximum h bits i.val = (n i).toNat := by
    refine le_antisymm ((maxLoop_le _ _ _ _).mpr ⟨Nat.zero_le _,?_⟩) ?_
    · intro j hj
      have hh := (mem_screen.mp (he ⟨j,hj⟩) i).2
      have hn₀ : 0 ≤ n i := (by decide : (0:ℤ) ≤ 1).trans (hn i)
      exact Int.ofNat_le.mp (by simpa only [decodedPoints,Int.toNat_of_nonneg hn₀] using hh)
    · obtain ⟨r,hr⟩ := hf n (mem_screen.mpr fun i => ⟨hn i,le_rfl⟩)
      have hh := congrArg Int.toNat (congrFun hr i)
      simp only [decodedPoints,Int.toNat_ofNat] at hh
      rw [← hh]
      exact point_le_maximum h bits i.val r.val r.isLt
  have hn' : rectangleSides h bits = n := by
    funext i
    simp only [rectangleSides,H]
    exact Int.toNat_of_nonneg ((by decide : (0:ℤ) ≤ 1).trans (hn i))
  have hv : (∏ j ∈ range h.dimension, axisMaximum h bits j) = h.cells := by
    rw [← sides_volume,hn',← screen_card,hc]
  simp only [rectangleOK,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨hp,(pointDistinct_spec h bits).mpr hi⟩,?_⟩
  rw [productFits_eq _ _ _ _ hpos,one_mul,hv,if_pos le_rfl]

end Grid.RectReader
