import Grid.WhiteSamples
import Grid.SharpBoundary

/-! Appendix D. The two probabilities count distinct truth tables in the
same sample. Invariance on its own imposes no condition on the empty image. -/
namespace Grid.White
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def Closed (X : Finset G) (f : Finset (Finset G)) : Prop :=
  ∀ E ∈ f, ∀ z, shift E z ⊆ X → shift E z ∈ f

noncomputable def selected (X : Finset G) (keep : ℕ → Prop) := by
  classical
  exact (searches X).filter (fun f => ∃ A B T, Valid X A B T ∧
    f = table X A B T ∧ keep T.card)

noncomputable def stablePart (X : Finset G) (S : Finset (Finset (Finset G))) := by
  classical
  exact S.filter (Closed X)

theorem selected_union (o : Anchor G) (X : Finset G) (keep : ℕ → Prop) [DecidablePred keep] :
    selected X keep = ((shapes o X).filter (fun T => keep T.card)).biUnion (byStart X) := by
  classical
  ext f
  rw [selected,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨_,A,B,T,h,rfl,hk⟩
    have k := h.rebase (o.loc T)
    have ht : o.norm T ∈ shapes o X := mem_shapes.mpr
      ⟨k.active,o.loc_norm h.active,k.mask.mono ((dual_fits k.active).mpr k.fits)⟩
    exact ⟨_,mem_filter.mpr ⟨ht,by simpa [Anchor.norm] using hk⟩,
      (mem_start ht).mpr ⟨_,_,k,(rebase_table ..).symm⟩⟩
  · rintro ⟨T,ht,hf⟩
    obtain ⟨hs,hk⟩ := mem_filter.mp ht
    obtain ⟨A,B,h,rfl⟩ := (mem_start hs).mp hf
    exact ⟨mem_searches.mpr ⟨_,_,_,h,rfl⟩,A,B,T,h,rfl,hk⟩

section
variable {H : Type} [LinearOrderedAddCommGroup H]
theorem partition_count (o : Anchor H) (X : Finset H) (keep : ℕ → Prop) [DecidablePred keep] :
    let S := selected X keep
    let U := (shapes o X).filter (fun T => keep T.card)
    (stablePart X S).card = (S ∩ good X).card + (U.biUnion (gap X)).card := by
  classical
  intro S U
  have equ : S = U.biUnion (byStart X) := selected_union o X keep
  have eq : stablePart X S = (S ∩ good X) ∪ U.biUnion (gap X) := by
    ext f
    rw [stablePart,mem_filter,mem_union,mem_inter,mem_good,mem_biUnion]
    constructor
    · rintro ⟨hf,hc⟩
      by_cases he : ∅ ∈ f
      · right
        rw [equ] at hf
        obtain ⟨T,ht,hb⟩ := mem_biUnion.mp hf
        exact ⟨T,ht,mem_filter.mpr ⟨hb,he,hc⟩⟩
      · have hs := mem_searches.mp (mem_filter.mp hf).1
        left
        refine ⟨hf,hs,?_⟩
        obtain ⟨A,B,T,_,rfl⟩ := hs
        exact dictionary_table.mpr ⟨he,hc⟩
    · rintro (⟨hf,⟨A,B,T,_,rfl⟩,hd⟩ | ⟨T,ht,hg⟩)
      · exact ⟨hf,(dictionary_table.mp hd).2⟩
      · obtain ⟨hb,_,hc⟩ := mem_filter.mp hg
        rw [equ]
        exact ⟨mem_biUnion.mpr ⟨T,ht,hb⟩,hc⟩
  have dis : Disjoint (S ∩ good X) (U.biUnion (gap X)) := by
    apply disjoint_left.mpr
    intro f hf hg
    obtain ⟨⟨A,B,T,_,rfl⟩,hd⟩ := mem_good.mp (mem_inter.mp hf).2
    obtain ⟨_,_,hh⟩ := mem_biUnion.mp hg
    exact (dictionary_table.mp hd).1 (mem_filter.mp hh).2.1
  rw [eq,card_union_of_disjoint dis]

end

private theorem probability_arithmetic (a c g m : ℕ) (hm : 0 < m)
    (part : a = c + g) (bound : 2*g ≤ m) :
    let q := (a:ℚ)/m - (c:ℚ)/m
    0 ≤ q ∧ q ≤ 1/2 ∧ (q = 1/2 ↔ 2*g = m) := by
  intro q
  have hp : (0:ℚ) < m := by exact_mod_cast hm
  have eq : q = (g:ℚ)/m := by
    dsimp only [q]
    rw [part,Nat.cast_add,add_div,add_sub_cancel_left]
  rw [eq,div_le_div_iff hp (by norm_num),div_eq_div_iff hp.ne' (by norm_num),one_mul,mul_comm (g:ℚ)]
  exact ⟨by positivity,by exact_mod_cast bound,by norm_cast⟩

theorem probability_gap {d : ℕ} (X : Finset (Fin d → ℤ)) (hx : 1 < X.card)
    (w : ℕ) (hw : 0 < w) (hn : w ≤ X.card)
    (keep : ℕ → Prop) (yes : keep w) (lo : ∀ k, keep k → w ≤ k) :
    let S := selected X keep
    let q := ((stablePart X S).card:ℚ) / S.card - ((S ∩ good X).card:ℚ) / S.card
    0 < S.card ∧ 0 ≤ q ∧ q ≤ 1/2 ∧ (q = 1/2 ↔ X.card - boundary X < w) := by
  letI := Isolation.lexOrder d
  classical
  intro S q
  let o := axes (Fin d)
  let U := (shapes o X).filter (fun T => keep T.card)
  have he : S = U.biUnion (byStart X) := selected_union o X keep
  obtain ⟨pos,bd,eq⟩ := samples o X w hw hn keep yes lo
  change 0 < (U.biUnion (byStart X)).card at pos
  change 2 * (U.biUnion (gap X)).card ≤ (U.biUnion (byStart X)).card at bd
  rw [← he] at pos bd
  have ar := probability_arithmetic _ _ _ _ pos (partition_count o X keep) bd
  refine ⟨pos,ar.1,ar.2.1,ar.2.2.trans ?_⟩
  rw [he]
  refine eq.trans ?_
  obtain ⟨low,v,hv,av⟩ := attained hx
  unfold overlap at av
  constructor
  · intro h
    have := h v hv
    omega
  · intro h z hz
    have := low z hz
    omega

end Grid.White
