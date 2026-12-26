import Grid.FacePairs
import Grid.EstimatesCorrections
/-! Pairwise inclusion and exclusion with the multiplicities of actual colourings. -/
namespace Grid
open Finset Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n x : ι → ℤ} {i j : ι} {D : Finset (ι → ℤ)}

theorem weighted_remainder {α J : Type} [DecidableEq α] (s : Finset J)
    (F : J → Finset α) (w : α → ℚ) (hw : ∀ x, 0 ≤ w x) {K : ℚ} (hK : 0 ≤ K)
    (hp : ∀ i j, i ≠ j → ∑ x ∈ F i ∩ F j, w x ≤ K) :
    (∑ i ∈ s, ∑ x ∈ F i, w x) - ∑ x ∈ s.biUnion F, w x ≤ (s.card:ℚ)^2*K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h : ∑ x ∈ F a ∩ s.biUnion F, w x ≤ s.card*K := by
      rw [inter_biUnion]
      apply (weighted_union s _ w hw).trans
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun j hj => hp a j (by
        intro he; exact ha (he.symm ▸ hj)))
    rw [sum_insert ha, biUnion_insert, card_insert_of_not_mem ha, Nat.cast_add, Nat.cast_one]
    have he := sum_union_inter (s₁:=F a) (s₂:=s.biUnion F) (f:=w)
    linarith only [he,ih,h,hK,mul_nonneg (Nat.cast_nonneg (α:=ℚ) s.card) hK]

def missWall (n : ι → ℤ) (u : ι × Bool) := (box n \ panel n u).powerset

theorem missed_pair (n : ι → ℤ) (u v : ι × Bool) :
    missWall n u ∩ missWall n v = (box n \ (panel n u ∪ panel n v)).powerset := by
  ext D
  simp only [missWall,mem_inter,mem_powerset,Finset.subset_iff,mem_sdiff,mem_union]
  constructor
  · rintro ⟨hl,hr⟩ x hx
    exact ⟨(hl hx).1,not_or.mpr ⟨(hl hx).2,(hr hx).2⟩⟩
  · intro h
    exact ⟨fun _ hx => ⟨(h hx).1,(not_or.mp (h hx).2).1⟩,
      fun _ hx => ⟨(h hx).1,(not_or.mp (h hx).2).2⟩⟩

theorem event_estimate {J : Type} [Fintype J] (hn : ∀ j, 1 ≤ n j) (l : ι)
    (hl : ∀ j, n j ≤ n l) (hN : 2 ≤ (n l).toNat)
    (u : J → ι × Bool) (hu : Function.Injective u)
    {a b : ℚ} (ha : 0 < a) (hb : 0 ≤ b) (S : Finset (Finset (ι → ℤ)))
    (hs : S ⊆ (box n).powerset)
    (he : (box n).powerset \ S = univ.biUnion (fun j => missWall n (u j))) :
    EventBounds (Fintype.card J) (exponent (n l).toNat (area n l)) (b/(a+b))
      (∑ j, (b/(a+b))^area n (u j).1)
      (1 - ∑ D ∈ S, weight a b ((a+b)^(box n).card) (box n) D) := by
  let w := weight a b ((a+b)^(box n).card) (box n)
  let F := fun j => missWall n (u j)
  have hc : 0 < a+b := by linarith
  have hw : ∀ D, 0 ≤ w D := wt_nonneg ha.le hb (by positivity) _
  have hx : (∑ D ∈ univ.biUnion F, w D) = 1 - ∑ D ∈ S, w D := by
    rw [← he,sum_sdiff_eq_sub hs,wt_total,div_self (by positivity)]
  have hy : (∑ j, (b/(a+b))^area n (u j).1) = ∑ j, ∑ D ∈ F j, w D := by
    refine sum_congr rfl fun j _ => ?_
    rw [← panel_card hn (u j)]
    exact (wt_miss_ratio _ _ hc (panel_sub _ _)).symm
  rw [← hx,hy]
  refine ⟨sum_nonneg (fun D _ => hw D),fun hz hz' =>
    ⟨sub_nonneg.mpr (weighted_union univ F w hw),?_⟩⟩
  refine weighted_remainder univ F w hw (pow_nonneg hz _) ?_
  intro r s h
  dsimp only [F,w]
  rw [missed_pair,wt_miss_ratio _ _ hc (union_subset (panel_sub ..) (panel_sub ..))]
  exact pow_le_pow_of_le_one hz hz' (panel_pair hn l hl hN _ _ (fun e => h (hu e)))

end Grid
