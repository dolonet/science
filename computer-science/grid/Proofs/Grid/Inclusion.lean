import Grid.LowerFaces
/-! Exact inclusion-exclusion over all lower faces, including unit axes. -/
namespace Grid
open Finset Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n x : ι → ℤ} {i j : ι} {D : Finset (ι → ℤ)}

namespace Inclusion
variable {X : Finset (ι → ℤ)} {J : Finset ι}

def meets (X : Finset (ι → ℤ)) (J : Finset ι) :=
  X.powerset.filter fun D => ∀ j ∈ J, ∃ x ∈ D, x j = 0

def avoids (X : Finset (ι → ℤ)) (J : Finset ι) :=
  X.filter fun x => ∀ j ∈ J, x j ≠ 0

theorem meets_sub (X : Finset (ι → ℤ)) (J : Finset ι) (i : ι) :
    meets (avoids X {i}) J ⊆ meets X J := by
  intro D hd
  obtain ⟨hs,he⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨powerset_mono.mpr (filter_subset _ _) hs,he⟩

theorem meets_insert (X : Finset (ι → ℤ)) (J : Finset ι) (i : ι) :
    meets X (insert i J) = meets X J \ meets (avoids X {i}) J := by
  ext D
  simp only [meets,avoids,mem_sdiff,mem_filter,mem_powerset,forall_mem_insert,mem_singleton,forall_eq]
  constructor
  · rintro ⟨h,⟨x,hx,e⟩,hJ⟩
    exact ⟨⟨h,hJ⟩,fun ha => (mem_filter.mp (ha.1 hx)).2 e⟩
  · rintro ⟨⟨h,hJ⟩,he⟩
    refine ⟨h,?_,hJ⟩
    by_contra hf
    exact he ⟨fun x hx => mem_filter.mpr ⟨h hx,fun e => hf ⟨x,hx,e⟩⟩,hJ⟩

theorem avoids_insert (X : Finset (ι → ℤ)) (J : Finset ι) (i : ι) :
    avoids X (insert i J) = avoids (avoids X {i}) J := by
  ext x
  simp [avoids,and_assoc]

theorem formula (a : ℤ) (X : Finset (ι → ℤ)) (J : Finset ι) :
    ∑ D ∈ meets X J, a^D.card =
    ∑ K ∈ J.powerset, (-1:ℤ)^K.card * (a+1)^(avoids X K).card := by
  induction J using Finset.induction_on generalizing X with
  | empty =>
    simpa [meets,avoids] using sum_pow_mul_eq_add_pow a 1 X
  | @insert i J hi ih =>
    rw [meets_insert,sum_sdiff_eq_sub (meets_sub _ _ _),ih,ih,sum_powerset_insert hi,sub_eq_add_neg,
      ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun K hK => ?_
    have he : i ∉ K := fun h => hi (mem_powerset.mp hK h)
    rw [card_insert_of_not_mem he,pow_succ,avoids_insert]
    ring

theorem avoids_card (n : ι → ℤ) (K : Finset ι) :
    (avoids (box n) K).card = ∏ j, (n j - if j ∈ K then 1 else 0).toNat := by
  let l := fun j => if j ∈ K then (1:ℤ) else 0
  have he : avoids (box n) K = rect l (n-1) := by
    ext x
    rw [avoids,mem_filter,mem_box,mem_rect]
    simp only [Pi.sub_apply,Pi.one_apply]
    constructor
    · rintro ⟨h,hK⟩ j
      have := h j
      dsimp only [l]
      split
      next hj => have := hK j hj; omega
      next => omega
    · intro h
      constructor
      · intro j
        have := h j; dsimp only [l] at this; split at this <;> omega
      · intro j hj
        have := h j
        simp [l,hj] at this
        omega
  rw [he,rect_card]
  refine prod_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply,Pi.one_apply,l]
  congr 1
  omega

theorem meets_all (n : ι → ℤ) (i : ι) :
    meets (box n) univ = shapes (axes ι) (screen n) := by
  ext D
  constructor
  · intro hd
    obtain ⟨h,he⟩ := mem_filter.mp hd
    have hs := mem_powerset.mp h
    obtain ⟨x,hx,_⟩ := he i (mem_univ i)
    apply hit_shape ⟨x,hx⟩ _ hs
    intro j
    obtain ⟨y,hy,ey⟩ := he j (mem_univ _)
    exact mem_hit.mpr ⟨hs,y,hy,mem_filter.mpr ⟨hs hy,ey⟩⟩
  · intro hd
    refine mem_filter.mpr ⟨mem_powerset.mpr (shape_in_box hd),fun j _ => ?_⟩
    obtain ⟨x,hx,e⟩ := (mem_hit.mp (lower_hit hd j)).2
    exact ⟨x,hx,(mem_filter.mp e).2⟩

def L (c : ℤ) (n : ι → ℤ) :=
  ∑ K ∈ (univ : Finset ι).powerset, (-1:ℤ)^K.card *
    c^(∏ j, (n j - if j ∈ K then 1 else 0).toNat)

theorem lower_counts (n : ι → ℤ) (i : ι) :
    ((figures (axes ι) (screen n)).card : ℤ) = L 2 n ∧
    ((fullSearches (screen n)).card : ℤ) = L 3 n := by
  rw [window_count_figures,window_count_full (axes ι)]
  constructor
  · simpa only [meets_all n i,one_pow,sum_const,nsmul_eq_mul,mul_one,avoids_card,L,
      show (1:ℤ)+1 = 2 by norm_num] using formula 1 (box n) univ
  · push_cast
    simpa only [meets_all n i,avoids_card,L,show (2:ℤ)+1 = 3 by norm_num] using
      formula 2 (box n) univ

end Inclusion
end Grid
