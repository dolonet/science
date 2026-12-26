import Grid.SharpLine

/-! The interval plus separated powers of two used for lower sharpness. -/

namespace Grid.LossWindowLine
open Finset

def core (m : ℕ) : Finset ℤ := interval 0 ((m:ℤ)-1)

def sparse (m : ℕ) : Finset ℤ :=
  (range (m-1)).image (fun j => (m:ℤ)*(2:ℤ)^(j+1))

def window (m : ℕ) : Finset ℤ := core m ∪ sparse m

theorem mem_core {m : ℕ} {a : ℤ} : a ∈ core m ↔ 0 ≤ a ∧ a < m := by
  rw [core,mem_interval]
  omega

theorem mem_sparse {m : ℕ} {a : ℤ} :
    a ∈ sparse m ↔ ∃ j < m-1, a = (m:ℤ)*(2:ℤ)^(j+1) := by
  simp only [sparse,mem_image,mem_range,eq_comm (a:=a)]

private theorem sparse_ge {m : ℕ} {a : ℤ} (ha : a ∈ sparse m) : 2*(m:ℤ) ≤ a := by
  obtain ⟨j,_,rfl⟩ := mem_sparse.mp ha
  have h : (2:ℤ) ≤ 2^(j+1) := by
    simpa only [pow_one] using (pow_le_pow_right (by norm_num : (1:ℤ) ≤ 2)
      (show 1 ≤ j+1 by omega))
  simpa only [mul_comm (2:ℤ) (m:ℤ)] using
    mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ m by positivity)

theorem window_nonneg {m : ℕ} {a : ℤ} (ha : a ∈ window m) : 0 ≤ a := by
  rcases mem_union.mp ha with h | h
  · exact (mem_core.mp h).1
  · have := sparse_ge h
    omega

theorem window_card {m : ℕ} (hm : 0 < m) : (window m).card = 2*m-1 := by
  have hcore : (core m).card = m := by
    rw [core,card_interval]
    simp
  have hsparse : (sparse m).card = m-1 := by
    unfold sparse
    rw [card_image_of_injective,card_range]
    intro a b h
    have hpos : (0:ℤ) < m := by exact_mod_cast hm
    have hh := (pow_right_injective (by norm_num : (0:ℤ) < 2) (by norm_num))
      (mul_left_cancel₀ hpos.ne' h)
    omega
  have hd : Disjoint (core m) (sparse m) := disjoint_left.mpr fun a ha hab => by
    have h₁ := (mem_core.mp ha).2
    have h₂ := sparse_ge hab
    omega
  rw [window,card_union_of_disjoint hd,hcore,hsparse]
  omega

private theorem multiple_gap {m u v : ℤ} (hm : 0 < m) (h : m*u < m*v) :
    m ≤ m*v-m*u := by
  have hl : u < v := by
    by_contra hn
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (le_of_not_gt hn) hm.le)) h
  have he := mul_le_mul_of_nonneg_left (by omega : (1:ℤ) ≤ v-u) hm.le
  rwa [mul_one,mul_sub] at he

private theorem sparse_gap {m : ℕ} {a c : ℤ} (hm : 0 < m)
    (ha : a ∈ sparse m) (hc : c ∈ sparse m) (h : a < c) : (m:ℤ) ≤ c-a := by
  obtain ⟨j,_,rfl⟩ := mem_sparse.mp ha
  obtain ⟨k,_,rfl⟩ := mem_sparse.mp hc
  exact multiple_gap (by exact_mod_cast hm) h

private theorem pow_two_odd_part {a b : ℕ} (h : b < a) :
    ∃ q : ℤ, 2^a-2^b = (2:ℤ)^b*(2*q+1) := by
  let c := a-b-1
  have he : a = b+(c+1) := by dsimp only [c]; omega
  refine ⟨2^c-1,?_⟩
  rw [he,pow_add,pow_succ]
  ring

private theorem odd_part_exp_unique {b d : ℕ} {q r : ℤ}
    (h : (2:ℤ)^b*(2*q+1) = (2:ℤ)^d*(2*r+1)) : b = d := by
  have forbid : ∀ {i j : ℕ} {s t : ℤ}, i < j →
      (2:ℤ)^i*(2*s+1) ≠ (2:ℤ)^j*(2*t+1) := by
    intro i j s t hij he
    let k := j-i-1
    have hk : j = i+(k+1) := by dsimp only [k]; omega
    rw [show (2:ℤ)^j*(2*t+1) = (2:ℤ)^i*(2*((2:ℤ)^k*(2*t+1))) from by
      rw [hk,pow_add,pow_succ]
      ring] at he
    have hh := mul_left_cancel₀ (by positivity : (2:ℤ)^i ≠ 0) he
    omega
  rcases lt_trichotomy b d with hlt | he | hgt
  · exact False.elim (forbid hlt h)
  · exact he
  · exact False.elim (forbid hgt h.symm)

private theorem power_difference_unique {a b c d : ℕ} (hab : b < a) (hcd : d < c)
    (h : (2:ℤ)^a-2^b = (2:ℤ)^c-2^d) : a = c := by
  obtain ⟨q,hq⟩ := pow_two_odd_part hab
  obtain ⟨r,hr⟩ := pow_two_odd_part hcd
  have he := odd_part_exp_unique (hq.symm.trans (h.trans hr))
  rw [he] at h
  apply pow_right_injective (by norm_num : (0:ℤ) < 2) (by norm_num)
  change (2:ℤ)^a = 2^c
  omega

/-- For a short positive displacement only the interval overlaps. -/
theorem short_overlap {m : ℕ} (hm : 0 < m) {z : ℤ} (hz : 0 < z) (hz' : z < m) :
    window m ∩ shift (window m) z = interval z ((m:ℤ)-1) := by
  ext a
  rw [mem_inter,mem_shift,mem_interval]
  constructor
  · rintro ⟨ha,hc⟩
    have haCore : a ∈ core m := by
      rcases mem_union.mp ha with h | h
      · exact h
      · exfalso
        rcases mem_union.mp hc with hc | hc
        · have hb := sparse_ge h
          have hd := (mem_core.mp hc).2
          omega
        · have hh := sparse_gap hm hc h (by omega)
          omega
    have ha' := (mem_core.mp haCore).2
    have hc' := window_nonneg hc
    exact ⟨by omega,by omega⟩
  · rintro ⟨ha,hc⟩
    exact ⟨mem_union.mpr (Or.inl (mem_core.mpr ⟨by omega,by omega⟩)),
      mem_union.mpr (Or.inl (mem_core.mpr ⟨by omega,by omega⟩))⟩

theorem short_overlap_neg {m : ℕ} (hm : 0 < m) {z : ℤ} (hz : 0 < z) (hz' : z < m) :
    window m ∩ shift (window m) (-z) = interval 0 ((m:ℤ)-1-z) := by
  rw [← shift_overlap_neg,short_overlap hm hz hz']
  ext a
  rw [mem_shift,mem_interval,mem_interval]
  omega

/-- Large displacements have at most one pair from the core to the sparse
part and at most one pair with both endpoints in the sparse part. -/
theorem long_overlap {m : ℕ} (hm : 0 < m) {z : ℤ} (hz : (m:ℤ) ≤ z) :
    overlap (window m) z ≤ 2 := by
  let U := window m ∩ shift (window m) z
  let L := U.filter (fun a => a-z ∈ core m)
  let H := U.filter (fun a => a-z ∈ sparse m)
  have hc : U ⊆ L ∪ H := by
    intro a ha
    rcases mem_union.mp (mem_shift.mp (mem_inter.mp ha).2) with h | h
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨ha,h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨ha,h⟩))
  have hs (a : ℤ) (ha : a ∈ U) : a ∈ sparse m := by
    obtain ⟨hw,hshift⟩ := mem_inter.mp ha
    have hh := window_nonneg (mem_shift.mp hshift)
    refine (mem_union.mp hw).resolve_left ?_
    intro h
    have h₀ := (mem_core.mp h).2
    omega
  have hl : L.card ≤ 1 := card_le_one.mpr (fun a ha c hc => by
    have ha' := mem_filter.mp ha
    have hc' := mem_filter.mp hc
    have ha₀ := mem_core.mp ha'.2
    have hc₀ := mem_core.mp hc'.2
    have ha₁ := hs a ha'.1
    have hc₁ := hs c hc'.1
    rcases lt_trichotomy a c with h | h | h
    · have hh := sparse_gap hm ha₁ hc₁ h
      omega
    · exact h
    · have hh := sparse_gap hm hc₁ ha₁ h
      omega)
  have hh : H.card ≤ 1 := card_le_one.mpr (fun a ha c hc => by
    have ha' := mem_filter.mp ha
    have hc' := mem_filter.mp hc
    obtain ⟨i,_,hi⟩ := mem_sparse.mp (hs a ha'.1)
    obtain ⟨j,_,hj⟩ := mem_sparse.mp ha'.2
    obtain ⟨k,_,hk⟩ := mem_sparse.mp (hs c hc'.1)
    obtain ⟨l,_,hl⟩ := mem_sparse.mp hc'.2
    have hm' : (0:ℤ) < m := by exact_mod_cast hm
    have hpow : StrictMono (fun u : ℕ => (2:ℤ)^u) := pow_right_strictMono (by norm_num)
    have hji : j+1 < i+1 := by
      by_contra hn
      have h := mul_le_mul_of_nonneg_left (hpow.monotone (le_of_not_gt hn)) hm'.le
      omega
    have hlk : l+1 < k+1 := by
      by_contra hn
      have h := mul_le_mul_of_nonneg_left (hpow.monotone (le_of_not_gt hn)) hm'.le
      omega
    have he : (m:ℤ)*((2:ℤ)^(i+1)-2^(j+1)) = (m:ℤ)*((2:ℤ)^(k+1)-2^(l+1)) := by
      rw [mul_sub,mul_sub,← hi,← hj,← hk,← hl]
      ring
    have heng := power_difference_unique hji hlk (mul_left_cancel₀ hm'.ne' he)
    rw [hi,hk,heng])
  exact (card_le_card hc).trans ((card_union_le L H).trans (Nat.add_le_add hl hh))

theorem overlap_one {m : ℕ} (hm : 4 ≤ m) : overlap (window m) 1 = m-1 := by
  rw [overlap,short_overlap (by omega) (by decide : (0:ℤ) < 1) (by omega),card_interval]
  have h := Int.toNat_of_nonneg (show (0:ℤ) ≤ (m:ℤ)-1-1+1 by omega)
  omega

theorem boundary_window {m : ℕ} (hm : 4 ≤ m) : boundary (window m) = m := by
  have hcard := window_card (show 0 < m by omega)
  have hn : 1 < (window m).card := by omega
  refine boundary_unique hn ?_ ⟨1,by decide,?_⟩
  · intro z hz
    rcases le_or_gt 0 z with h | h
    · have hz' : 0 < z := lt_of_le_of_ne h hz.symm
      change m + overlap (window m) z ≤ _
      by_cases hl : z < m
      · rw [overlap,short_overlap (by omega) hz' hl,card_interval]
        have hcast := Int.toNat_of_nonneg (show (0:ℤ) ≤ (m:ℤ)-1-z+1 by omega)
        omega
      · have hh := long_overlap (show 0 < m by omega) (le_of_not_gt hl)
        omega
    · rw [show (window m ∩ shift (window m) z).card = overlap (window m) (-z) from
        (overlap_neg _ _).symm]
      by_cases hl : -z < m
      · rw [overlap,short_overlap (by omega) (by omega) hl,card_interval]
        have hcast := Int.toNat_of_nonneg (show (0:ℤ) ≤ (m:ℤ)-1-(-z)+1 by omega)
        omega
      · have hh := long_overlap (show 0 < m by omega) (le_of_not_gt hl)
        omega
  · rw [overlap_one hm,hcard]
    omega

end Grid.LossWindowLine
