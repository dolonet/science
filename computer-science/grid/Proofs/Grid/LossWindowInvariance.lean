import Grid.LossWindowBounds
import Grid.WhiteProbability

/-! Translation invariance without requiring rejection of the empty image. -/

namespace Grid
open Finset White

variable {G : Type} [AddCommGroup G] [DecidableEq G] {X A B : Finset G}

private theorem empty_only_table (X : Finset G) :
    table X ∅ X {0} = {∅} := by
  ext E
  constructor
  · intro h
    obtain ⟨he,z,hz,_,hw⟩ := mem_table.mp h
    obtain rfl := mem_singleton.mp hz
    rw [shift_zero] at hw
    apply mem_singleton.mpr
    by_contra hn
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
    exact disjoint_left.mp hw (he hx) hx
  · intro h
    obtain rfl := mem_singleton.mp h
    exact mem_table.mpr ⟨empty_subset _,0,mem_singleton_self _,by simp [Matches]⟩

private theorem empty_only_closed (X : Finset G) : Closed X {∅} := by
  intro E hE z _
  obtain rfl := mem_singleton.mp hE
  simp

private theorem pure_white_single_full (h : Valid X ∅ B {0})
    (hc : Closed X (table X ∅ B {0})) : B = X := by
  have hB : B ⊆ X := by simpa using h.white (mem_singleton_self 0)
  apply Subset.antisymm hB
  by_contra hn
  obtain ⟨x,hx,hxB⟩ := not_subset.mp hn
  have hb : B.Nonempty := by simpa using h.mask
  obtain ⟨y,hy⟩ := hb
  have he : ({x} : Finset G) ∈ table X ∅ B {0} := by
    refine mem_table.mpr ⟨singleton_subset_iff.mpr hx,0,mem_singleton_self _,?_⟩
    simpa [Matches,disjoint_singleton_right] using hxB
  have hshift : shift ({x} : Finset G) (y-x) = {y} := by
    simp [shift,add_comm x,sub_add_cancel]
  have hs : shift ({x} : Finset G) (y-x) ⊆ X := by
    rw [hshift]
    exact singleton_subset_iff.mpr (hB hy)
  have hc' := hc _ he _ hs
  rw [hshift] at hc'
  obtain ⟨_,z,hz,_,hw⟩ := mem_table.mp hc'
  obtain rfl := mem_singleton.mp hz
  rw [shift_zero] at hw
  exact disjoint_left.mp hw hy (mem_singleton_self y)

private theorem closed_dictionary_failure_eq (h : Valid X A B {0})
    (hd : ¬ Dictionary X (table X A B {0})) (hc : Closed X (table X A B {0})) :
    table X A B {0} = {∅} := by
  have he : ∅ ∈ table X A B {0} := Classical.byContradiction
    (fun h => hd (dictionary_table.mpr ⟨h,hc⟩))
  obtain ⟨_,z,hz,ha,_⟩ := mem_table.mp he
  obtain rfl := mem_singleton.mp hz
  have ha' : A = ∅ := by
    rw [shift_zero] at ha
    exact Subset.antisymm ha (empty_subset _)
  subst A
  rw [pure_white_single_full h hc]
  exact empty_only_table X

theorem good_subset_stablePart (X : Finset G) : good X ⊆ stablePart X (searches X) := by
  classical
  intro f hf
  obtain ⟨hs,hd⟩ := mem_good.mp hf
  refine mem_filter.mpr ⟨mem_searches.mpr hs,?_⟩
  obtain ⟨A,B,T,_,rfl⟩ := hs
  exact (dictionary_table.mp hd).2

/-- Among the failing single-position searches, exactly one is nonetheless
translation invariant, namely the search that accepts only the empty image. -/
theorem single_invariance_failure_count (o : Anchor G) (hn : 1 < X.card) :
    (byStart X (o.norm {0}) \ stablePart X (searches X)).card + 1 =
      (byStart X (o.norm {0}) \ good X).card := by
  classical
  let C := byStart X (o.norm {0})
  let I := stablePart X (searches X)
  let e : Finset (Finset G) := {∅}
  have hX : X.Nonempty := card_pos.mp (by omega)
  have heC : e ∈ C := by
    have h : Valid X ∅ X {0} := ⟨by simp,by simpa using hX,by simp,by simp⟩
    exact (mem_single_start o hX).mpr ⟨∅,X,h,(empty_only_table X).symm⟩
  have hCS : C ⊆ searches X := by
    intro f hf
    obtain ⟨A,B,h,hf'⟩ := (mem_single_start o hX).mp hf
    exact mem_searches.mpr ⟨A,B,{0},h,hf'⟩
  have heI : e ∈ I := mem_filter.mpr ⟨hCS heC,empty_only_closed X⟩
  have heD : e ∉ good X := by
    intro he
    have hd := (mem_good.mp he).2
    rw [show e = table X ∅ X {0} from (empty_only_table X).symm] at hd
    exact (not_nonempty_empty ((theorem4_simple o
      (show Valid X ∅ X {0} from ⟨by simp,by simpa using hX,by simp,by simp⟩)).mp hd).1)
  have he : C \ I = (C \ good X).erase e := by
    ext f
    rw [mem_sdiff,mem_erase,mem_sdiff]
    constructor
    · exact fun ⟨hf,hi⟩ => ⟨fun h => hi (h.symm ▸ heI),hf,fun hd =>
        hi (good_subset_stablePart X hd)⟩
    · rintro ⟨hne,hf,hd⟩
      refine ⟨hf,fun hi => hne ?_⟩
      obtain ⟨A,B,h,rfl⟩ := (mem_single_start o hX).mp hf
      have hh := (mem_filter.mp hi).2
      exact closed_dictionary_failure_eq h (fun hg =>
        hd (mem_good.mpr ⟨⟨A,B,{0},h,rfl⟩,hg⟩)) hh
  change (C \ I).card+1 = (C \ good X).card
  rw [he,card_erase_add_one (mem_sdiff.mpr ⟨heC,heD⟩)]

/-- Translation invariance alone obeys the same upper bound as the dictionary
criterion. The lower bound excludes the all-free label and the unique
translation-invariant white search with one position. -/
theorem lossWindow_invariance_probability (X : Finset G) (o : Anchor G) (ord : LinearOrder G)
    (hadd : letI := ord; ∀ x y v : G, x < y → x+v < y+v) (hn : 1 < X.card) :
    let b := boundary X
    let I := stablePart X (searches X)
    ((4/3:ℚ)*(2/3:ℚ)^b-2*(1/3:ℚ)^X.card)/(1+4*(2/3:ℚ)^b) ≤
      1-I.card/(searches X).card ∧
      1-I.card/(searches X).card ≤ ((b:ℚ)^2+5*b+16)*(2/3:ℚ)^b := by
  classical
  let b := boundary X
  let C := byStart X (o.norm {0})
  let S := searches X
  let I := stablePart X S
  let L := (4/3:ℚ)*(2/3:ℚ)^b-2*(1/3:ℚ)^X.card
  let U := 1+4*(2/3:ℚ)^b
  have hX : X.Nonempty := card_pos.mp (by omega)
  have hS : 0 < (S.card:ℚ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 3)) (lossWindow_searches_lower X o hn)
  have hnorm : 0 < (S.card:ℚ)/3^X.card := by positivity
  have hU : (S.card:ℚ)/3^X.card ≤ U :=
    (lossWindow_searches_upper X o ord hadd hX (attained hn).1).le
  have hL : 0 ≤ L := by
    dsimp only [L,b]
    linarith only [lossWindow_empty_correction X o hn,
      pow_nonneg (by norm_num : (0:ℚ) ≤ 2/3) (boundary X)]
  have hcount : ((C \ I).card:ℚ)+1 = ((C \ good X).card:ℚ) := by
    exact_mod_cast single_invariance_failure_count o hn
  have hcount' := congrArg (· / (3:ℚ)^X.card) hcount
  dsimp only at hcount'
  rw [add_div,← one_div_pow] at hcount'
  have hc := single_failure_mass o hn
  change ((C \ good X).card:ℚ)/3^X.card = _ at hc
  have hlow : L ≤ ((C \ I).card:ℚ)/3^X.card := by
    dsimp only [L,b]
    linarith only [badBlack_mass_lower X o hn,hcount',hc]
  have hsub : C \ I ⊆ S \ I := by
    intro f hf
    obtain ⟨hC,hI⟩ := mem_sdiff.mp hf
    obtain ⟨A,B,h,hf'⟩ := (mem_single_start o hX).mp hC
    exact mem_sdiff.mpr ⟨mem_searches.mpr ⟨A,B,{0},h,hf'⟩,hI⟩
  have hcard : ((C \ I).card:ℚ) ≤ ((S \ I).card:ℚ) := by exact_mod_cast card_le_card hsub
  have hIS : I ⊆ S := filter_subset _ _
  have he : 1-(I.card:ℚ)/S.card = (((S \ I).card:ℚ)/3^X.card)/((S.card:ℚ)/3^X.card) := by
    rw [card_sdiff hIS,Nat.cast_sub (card_le_card hIS),div_div_div_cancel_right _ (by positivity),
      sub_div,div_self hS.ne']
  change L/U ≤ 1-(I.card:ℚ)/S.card ∧
    1-(I.card:ℚ)/S.card ≤ ((b:ℚ)^2+5*b+16)*(2/3:ℚ)^b
  constructor
  · rw [he]
    apply (div_le_div_of_nonneg_left hL hnorm hU).trans
    apply div_le_div_of_nonneg_right _ hnorm.le
    exact hlow.trans (div_le_div_of_nonneg_right hcard (by positivity))
  · have hh : ((good X).card:ℚ) ≤ I.card := by exact_mod_cast card_le_card (good_subset_stablePart X)
    exact (sub_le_sub_left (div_le_div_of_nonneg_right hh hS.le) 1).trans
      (lossWindow_probability X o ord hadd hn).2

end Grid
