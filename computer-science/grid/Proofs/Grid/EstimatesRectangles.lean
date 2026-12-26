import Grid.EstimatesTransverse
import Grid.Boundary
import Grid.Enumeration

/-!
# Appendix C.1. The transverse bound on arbitrary rectangular grids

A fiber is specified by its length along i and its transverse volume.
Choose any one member and a transverse axis k on which it is shortened.
Its loss bounds the number of choices on the axes other than i and k.
The fixed transverse volume then recovers the omitted length k.
-/

namespace Grid.Estimates
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n h : ι → ℤ} {i k : ι}

theorem toNat_pos {x : ℤ} (hx : 1 ≤ x) : 0 < x.toNat :=
  Int.lt_toNat.mpr (by simpa using hx)

theorem toNat_inj {x y : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : x.toNat = y.toNat) :
    x = y := by
  have := congrArg Int.ofNat h
  change (x.toNat : ℤ) = y.toNat at this
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ x), Int.toNat_of_nonneg (by omega : 0 ≤ y)] at this

theorem area_pos (hh : h ∈ screen n) (i : ι) : 0 < area h i :=
  prod_pos fun l _ => toNat_pos (mem_screen.mp hh l).1

def projection (i k : ι) (h : ι → ℤ) (l : ι) : ℤ :=
  if l = i ∨ l = k then 1 else h l

theorem projection_mem (i k : ι) (hh : h ∈ screen n) :
    projection i k h ∈ screen (projection i k n) := by
  apply mem_screen.mpr
  intro l
  unfold projection
  split
  · exact ⟨le_rfl, le_rfl⟩
  · exact mem_screen.mp hh l

theorem projection_volume (h : ι → ℤ) (hk : k ≠ i) :
    (h k).toNat * volume (projection i k h) = area h i := by
  have hm : k ∈ (univ : Finset ι).erase i := mem_erase.mpr ⟨hk,mem_univ _⟩
  rw [← area_volume _ i]
  have hi : (projection i k h i).toNat = 1 := by simp [projection]
  rw [hi,one_mul]
  unfold area
  rw [← mul_prod_erase _ (fun j => (h j).toNat) hm,
      ← mul_prod_erase _ (fun j => (projection i k h j).toNat) hm]
  have he : (projection i k h k).toNat = 1 := by simp [projection]
  rw [he,one_mul]
  congr 1
  apply prod_congr rfl
  intro j hj
  obtain ⟨hj',hm'⟩ := mem_erase.mp hj
  simp [projection,hj',(mem_erase.mp hm').1]

theorem shortened_axis (hh : h ∈ screen n) (ha : area h i < area n i) :
    ∃ k, k ≠ i ∧ h k < n k := by
  by_contra hf
  have : area h i = area n i := by
    apply prod_congr rfl
    intro k hk
    have he := (mem_screen.mp hh k).2
    have : ¬ h k < n k := fun hlt => hf ⟨k,(mem_erase.mp hk).1,hlt⟩
    rw [le_antisymm he (not_lt.mp this)]
  exact ha.ne this

theorem shortened_loss (hh : h ∈ screen n) (hk : k ≠ i) (hl : h k < n k) :
    volume (projection i k n) ≤ area n i - area h i := by
  have hp : volume (projection i k h) ≤ volume (projection i k n) :=
    prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun l _ => Int.toNat_le_toNat (mem_screen.mp (projection_mem i k hh) l).2)
  have he : (h k).toNat + 1 ≤ (n k).toNat := by
    apply Int.lt_toNat.mpr
    rw [Int.toNat_of_nonneg (le_trans (by decide : (0:ℤ) ≤ 1) (mem_screen.mp hh k).1)]
    exact hl
  have hv := Nat.mul_le_mul_right (volume (projection i k n)) he
  rw [add_mul,one_mul,projection_volume n hk] at hv
  have hu := Nat.mul_le_mul_left (h k).toNat hp
  rw [projection_volume h hk] at hu
  omega

theorem fiber_card {s : Finset (ι → ℤ)} {a j : ℕ}
    (hs : ∀ h ∈ s, h ∈ screen n ∧ area h i + (a+1) = area n i ∧
        (h i).toNat+j = (n i).toNat) :
    s.card ≤ a+1 := by
  rcases s.eq_empty_or_nonempty with h0 | ⟨x,hx⟩
  · simp [h0]
  obtain ⟨hh,hx',_⟩ := hs x hx
  obtain ⟨k,hk,hkn⟩ := shortened_axis hh (show area x i < area n i by omega)
  have hb := shortened_loss hh hk hkn
  have hp : Set.InjOn (projection i k) ↑s := by
    intro u hu v hv he
    obtain ⟨hu',hua,huj⟩ := hs u hu
    obtain ⟨hv',hva,hvj⟩ := hs v hv
    have hu1 := (mem_screen.mp hu' i).1
    have hv1 := (mem_screen.mp hv' i).1
    funext l
    by_cases hi : l = i
    · subst l; exact toNat_inj hu1 hv1 (by omega)
    by_cases hj : l = k
    · subst l
      have ha : area u i = area v i := by omega
      rw [← projection_volume u hk,← projection_volume v hk,he] at ha
      have hpos : 0 < volume (projection i k v) :=
        prod_pos fun r _ => toNat_pos (mem_screen.mp (projection_mem i k hv') r).1
      exact toNat_inj (mem_screen.mp hu' k).1 (mem_screen.mp hv' k).1
        (Nat.eq_of_mul_eq_mul_right hpos ha)
    simpa [projection,hi,hj] using congrFun he l
  have hsub : s.image (projection i k) ⊆ screen (projection i k n) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact projection_mem i k (hs u hu).1
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hp,screen_card] at hcard
  omega

theorem transverse_rectangles (hN : 2 ≤ (n i).toNat) (w : (ι → ℤ) → ℚ)
    (hw : ∀ h ∈ screen n, 0 ≤ w h ∧ w h ≤ 2*beta^(volume n - volume h)) :
    let s := ∑ h ∈ (screen n).filter (fun h => area h i < area n i), w h
    0 ≤ s ∧ s < 20*beta^(n i).toNat := by
  let N := (n i).toNat
  let t := area n i
  let S := (screen n).filter (fun h => area h i < t)
  let A := fun h => t - area h i - 1
  let J := fun h : ι → ℤ => N - (h i).toNat
  change 0 ≤ ∑ h ∈ S, w h ∧ ∑ h ∈ S, w h < 20*beta^N
  refine ⟨sum_nonneg (fun h hh => (hw h (mem_filter.mp hh).1).1),?_⟩
  have ha : ∀ h ∈ S, A h ∈ range (t-1) := by
    intro h hh
    obtain ⟨hh',ha⟩ := mem_filter.mp hh
    have := area_pos hh' i
    rw [mem_range]
    dsimp only [A]
    omega
  rw [← sum_fiberwise_of_maps_to ha]
  apply lt_of_le_of_lt _ (transverse_sum hN (t-1))
  apply sum_le_sum
  intro a ha'
  have hj : ∀ h ∈ S.filter (fun h => A h = a), J h ∈ range N := by
    intro h hh
    have h1 := (mem_filter.mp (mem_filter.mp hh).1).1
    have := toNat_pos (mem_screen.mp h1 i).1
    rw [mem_range]
    dsimp only [J]
    omega
  rw [← sum_fiberwise_of_maps_to hj]
  apply sum_le_sum
  intro j hj'
  let s := (S.filter (fun h => A h = a)).filter (fun h => J h = j)
  have he : ∀ h ∈ s, h ∈ screen n ∧ area h i + (a+1) = area n i ∧
        (h i).toNat+j = (n i).toNat := by
    intro h hh
    obtain ⟨hh,hj⟩ := mem_filter.mp hh
    obtain ⟨hh,ha⟩ := mem_filter.mp hh
    obtain ⟨hh,hm⟩ := mem_filter.mp hh
    have hl := Int.toNat_le_toNat (mem_screen.mp hh i).2
    dsimp only [J,A,N,t] at hj ha hm
    exact ⟨hh,by omega,by omega⟩
  have hm : ∀ h ∈ s, w h ≤ 2*beta^(N*(a+1)+j) := by
    intro h hh
    obtain ⟨hh',ha,hj⟩ := he h hh
    apply (hw h hh').2.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_of_le_one betaPos.le betaLt.le
    rw [← area_volume n i,← area_volume h i]
    have h1 : area h i = t-(a+1) := by dsimp only [t]; omega
    have h2 : (h i).toNat = N-j := by dsimp only [N]; omega
    rw [h1,h2]
    exact delta_lower (by have := mem_range.mp ha'; omega) (mem_range.mp hj').le
  apply le_trans (sum_le_card_nsmul s _ _ hm)
  rw [nsmul_eq_mul]
  have hc : (s.card : ℚ) ≤ (a:ℚ)+1 := by exact_mod_cast fiber_card he
  calc
    _ ≤ ((a:ℚ)+1)*(2*beta^(N*(a+1)+j)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) (pow_nonneg betaPos.le _))
    _ = _ := by ring

theorem transverse_row (n : ι → ℤ) (i : ι) (ht : area n i = 1) (w : (ι → ℤ) → ℚ) :
    (∑ h ∈ (screen n).filter (fun h => area h i < area n i), w h) = 0 := by
  apply sum_eq_zero
  intro h hh
  obtain ⟨hh,hl⟩ := mem_filter.mp hh
  have := area_pos hh i
  omega

end Grid.Estimates
