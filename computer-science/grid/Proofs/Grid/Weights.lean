import Grid.EstimatesRectangleFaces
/-! Count colourings by the support of a class of colours. C normalizes
against the entire screen even if X is a smaller box. -/
namespace Grid
open Finset
variable {α : Type} [DecidableEq α] {X U V : Finset α} {a b C : ℚ}

def weight (a b C : ℚ) (X D : Finset α) :=
  a^D.card * b^(X.card - D.card) / C

theorem wt_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (X D : Finset α) :
    0 ≤ weight a b C X D := by unfold weight; positivity

theorem wt_total (a b C : ℚ) (X : Finset α) :
    ∑ D ∈ X.powerset, weight a b C X D = (a+b)^X.card / C := by
  simp only [weight,← sum_div,sum_pow_mul_eq_add_pow]

theorem wt_miss (a b C : ℚ) (hu : U ⊆ X) :
    ∑ D ∈ (X \ U).powerset, weight a b C X D =
      b^U.card * (a+b)^(X.card - U.card) / C := by
  have he := card_sdiff_add_card_eq_card hu
  rw [← card_sdiff hu,← sum_pow_mul_eq_add_pow,mul_sum,sum_div]
  refine sum_congr rfl fun D hd => ?_
  have h := card_le_card (mem_powerset.mp hd)
  rw [weight,show X.card - D.card = U.card + ((X \ U).card - D.card) by omega,pow_add]
  ring

theorem wt_miss_ratio (a b : ℚ) (h : 0 < a+b) (hu : U ⊆ X) :
    ∑ D ∈ (X \ U).powerset, weight a b ((a+b)^X.card) X D =
    (b/(a+b))^U.card := by
  rw [wt_miss a b _ hu,div_pow,div_eq_div_iff (by positivity) (by positivity),
    mul_assoc,← pow_add,Nat.sub_add_cancel (card_le_card hu)]

def hit (X U : Finset α) := X.powerset \ (X \ U).powerset

theorem mem_hit {D : Finset α} : D ∈ hit X U ↔ D ⊆ X ∧ ∃ x ∈ D, x ∈ U := by
  simp only [hit,mem_sdiff,mem_powerset]
  constructor
  · rintro ⟨hd,h⟩
    refine ⟨hd,?_⟩
    by_contra hf
    exact h fun x hx => mem_sdiff.mpr ⟨hd hx,fun e => hf ⟨x,hx,e⟩⟩
  · rintro ⟨hd,x,hx,e⟩
    exact ⟨hd,fun h => (mem_sdiff.mp (h hx)).2 e⟩

theorem wt_hit (a b C : ℚ) (hu : U ⊆ X) :
    ∑ D ∈ hit X U, weight a b C X D =
    (a+b)^X.card / C - b^U.card * (a+b)^(X.card - U.card) / C := by
  rw [hit,eq_sub_iff_add_eq,← wt_miss a b C hu,← wt_total,
    sum_sdiff (powerset_mono.mpr (sdiff_subset _ _))]

theorem wt_hit_ratio (a b : ℚ) (h : 0 < a+b) (hu : U ⊆ X) :
    ∑ D ∈ hit X U, weight a b ((a+b)^X.card) X D = 1 - (b/(a+b))^U.card := by
  rw [hit,eq_sub_iff_add_eq,← wt_miss_ratio a b h hu,
    sum_sdiff (powerset_mono.mpr (sdiff_subset _ _)),wt_total,div_self (by positivity)]

theorem wt_hit_pair (a b C : ℚ) (hu : U ⊆ X) (hv : V ⊆ X) :
    ∑ D ∈ hit X U ∩ hit X V, weight a b C X D =
    (a+b)^X.card / C - b^U.card * (a+b)^(X.card - U.card) / C -
    b^V.card * (a+b)^(X.card - V.card) / C +
    b^(U ∪ V).card * (a+b)^(X.card - (U ∪ V).card) / C := by
  have he : hit X U ∪ hit X V = hit X (U ∪ V) := by
    ext D
    simp only [mem_union,mem_hit]
    constructor
    · rintro (⟨hd,x,hx,h⟩|⟨hd,x,hx,h⟩) <;> exact ⟨hd,x,hx,by tauto⟩
    · rintro ⟨hd,x,hx,h|h⟩
      · exact Or.inl ⟨hd,x,hx,h⟩
      · exact Or.inr ⟨hd,x,hx,h⟩
  have e := sum_union_inter (s₁:=hit X U) (s₂:=hit X V) (f:=weight a b C X)
  rw [he,wt_hit _ _ _ (union_subset hu hv),wt_hit _ _ _ hu,wt_hit _ _ _ hv] at e
  linarith only [e]

theorem weighted_union {J : Type} (s : Finset J) (E : J → Finset α) (w : α → ℚ)
    (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ s.biUnion E, w x ≤ ∑ j ∈ s, ∑ x ∈ E j, w x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [biUnion_insert,sum_insert hj]
    have h := sum_union_inter (s₁:=E j) (s₂:=s.biUnion E) (f:=w)
    have e : 0 ≤ ∑ x ∈ E j ∩ s.biUnion E, w x := sum_nonneg fun x _ => hw x
    linarith only [ih,h,e]

end Grid
