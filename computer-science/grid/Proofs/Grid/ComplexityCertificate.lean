import Grid.ComplexityTraversal
import Grid.ComplexityTwoSAT
import Grid.Shapes

/-!
# Section 7.3. Certificates on a general finite screen

A rule may have arbitrary offsets. Translate one occurrence into the
screen before storing the rule. Two subsets of the screen and one subset
of its difference set then suffice. The latter is stored as a bit vector
on ordered pairs, allowing repeated representations of a displacement.
-/

namespace Grid.Certificate
open Finset Succinct Recognition

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T E : Finset G} {f : Finset (Finset G)} {k : ℕ} {full : Bool}

theorem screen_fits (o : Anchor G) (hx : X.Nonempty) : fits X X = {0} := by
  ext v
  rw [fits_iff hx,mem_singleton]
  constructor
  · intro hs
    exact o.free hx ((eq_of_subset_of_card_le hs (shift_card X v).ge).trans (shift_zero X).symm)
  · rintro rfl
    simp

theorem patch_valid (hx : X.Nonempty) (he : E ⊆ X) :
    Valid X E (X \ E) {0} := by
  refine ⟨disjoint_sdiff,by rwa [union_sdiff_of_subset he],singleton_nonempty _,?_⟩
  simp [union_sdiff_of_subset he]

theorem patch_table (he : E ⊆ X) : table X E (X \ E) {0} = {E} := by
  ext U
  rw [mem_table,mem_singleton]
  constructor
  · rintro ⟨hu,v,hv,hm⟩
    obtain rfl := mem_singleton.mp hv
    have h := hm.upper hu
    rw [shift_zero,Finset.sdiff_sdiff_eq_self he] at h
    exact Subset.antisymm h (by simpa using hm.1)
  · rintro rfl
    exact ⟨he,0,mem_singleton_self _,by simp [Matches,disjoint_sdiff.symm]⟩

def Allowed (X : Finset G) (full : Bool) (f : Finset (Finset G)) :=
  ∃ A B T, Valid X A B T ∧ (full = true → T = fits X (A ∪ B)) ∧ f = table X A B T

theorem allowed_iff :
    Allowed X full f ↔ f ∈ (if full then fullSearches X else searches X) := by
  cases full
  · simp [Allowed,IsSearch]
  · simp only [Allowed,if_true,mem_full,forall_const]
    exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr_right (fun _ => and_comm)

theorem patch_allowed (o : Anchor G) (hx : X.Nonempty) (he : E ⊆ X) (full : Bool) :
    Allowed X full {E} :=
  ⟨_,_,_,patch_valid hx he,by simp [union_sdiff_of_subset he,screen_fits o hx],
   (patch_table he).symm⟩

abbrev Code (G : Type) := Finset G × Finset G × Finset G

def Check (X : Finset G) (full : Bool) (c : Code G) : Prop :=
  let (A,B,T) := c
  A ∪ B ⊆ X ∧ T ⊆ displacements X ∧ T.card ≤ X.card ∧
  Valid X A B T ∧ (full = true → T = fits X (A ∪ B))

noncomputable def decode (X : Finset G) (c : Code G) :=
  table X c.1 c.2.1 c.2.2

theorem fit_displacements (hs : A ⊆ X) (ha : A.Nonempty) :
    fits X A ⊆ displacements X := by
  intro z hz
  obtain ⟨i,hi⟩ := ha
  exact mem_image.mpr ⟨(i+z,i),mem_product.mpr ⟨(fits_iff ⟨i,hi⟩).mp hz (shifted hi z),
    hs hi⟩,by simp⟩

theorem encode (h : Allowed X full f) :
    ∃ c : Code G, Check X full c ∧ f = decode X c := by
  obtain ⟨A,B,T,h,hh,rfl⟩ := h
  obtain ⟨v,hv⟩ := h.active
  have hc := h.rebase v
  have hs : shift A v ∪ shift B v ⊆ X := by
    rw [← shift_union]
    exact h.fits _ hv
  refine ⟨(shift A v,shift B v,shift T (-v)),⟨hs,?_,shifts_bound hc,hc,?_⟩,
    (rebase_table ..).symm⟩
  · exact fun z hz => fit_displacements hs hc.mask ((fits_iff hc.mask).mpr (hc.fits _ hz))
  · intro hfull
    rw [hh hfull,← shift_union,fits_shift h.mask]

theorem decode_allowed {c : Code G} (h : Check X full c) :
    Allowed X full (decode X c) :=
  ⟨_,_,_,h.2.2.2.1,h.2.2.2.2,rfl⟩

/-- At most one dictionary entry per accepted image is needed. -/
def Dictionary (X : Finset G) (full : Bool) (f : Finset (Finset G)) (k : ℕ) :=
  ∃ D : Finset (Finset (Finset G)), D.card ≤ k ∧ (∀ d ∈ D, Allowed X full d) ∧ D.biUnion id = f

theorem list_all (o : Anchor G) (hx : X.Nonempty) (hf : f ⊆ X.powerset) (full : Bool) :
    Dictionary X full f f.card := by
  refine ⟨f.image (fun E => {E}),card_image_le,?_,?_⟩
  · intro d hd
    obtain ⟨E,he,rfl⟩ := mem_image.mp hd
    exact patch_allowed o hx (mem_powerset.mp (hf he)) _
  · ext E
    simp

theorem cap (o : Anchor G) (hx : X.Nonempty) (hf : f ⊆ X.powerset)
    (h : Dictionary X full f k) : Dictionary X full f (min k (2^X.card)) := by
  rcases le_total k (2^X.card) with hle|hle
  · rwa [min_eq_left hle]
  · obtain ⟨D,hd,h1,h2⟩ := list_all o hx hf full
    rw [min_eq_right hle,← Finset.card_powerset]
    exact ⟨D,hd.trans (card_le_card hf),h1,h2⟩

theorem certificate (o : Anchor G) (hx : X.Nonempty) (hf : f ⊆ X.powerset) :
    Dictionary X full f k ↔ ∃ C : Finset (Code G),
      C.card ≤ min k (2^X.card) ∧ (∀ c ∈ C, Check X full c) ∧ C.biUnion (decode X) = f := by
  classical
  constructor
  · intro h
    obtain ⟨D,hd,h1,rfl⟩ := cap o hx hf h
    let pick (d : Finset (Finset G)) :=
      if h : d ∈ D then (encode (h1 d h)).choose else (∅,∅,∅)
    have hp (d : Finset (Finset G)) (h : d ∈ D) :
        Check X full (pick d) ∧ d = decode X (pick d) := by
      simp only [pick,dif_pos h]
      exact (encode (h1 d h)).choose_spec
    refine ⟨D.image pick,card_image_le.trans hd,?_,?_⟩
    · intro c hc
      obtain ⟨d,h,rfl⟩ := mem_image.mp hc
      exact (hp d h).1
    · ext E
      simp only [mem_biUnion,mem_image,id_eq]
      constructor
      · rintro ⟨_,⟨d,h,rfl⟩,he⟩
        exact ⟨d,h,by rwa [(hp d h).2]⟩
      · rintro ⟨d,h,he⟩
        exact ⟨_,⟨d,h,rfl⟩,by rwa [← (hp d h).2]⟩
  · rintro ⟨C,hc,h1,rfl⟩
    refine ⟨C.image (decode X),card_image_le.trans (hc.trans (min_le_left ..)),?_,?_⟩
    · intro d hd
      obtain ⟨c,h,rfl⟩ := mem_image.mp hd
      exact decode_allowed (h1 _ h)
    · ext E
      simp only [mem_biUnion,mem_image,id_eq]
      constructor
      · rintro ⟨_,⟨c,h,rfl⟩,he⟩
        exact ⟨c,h,he⟩
      · rintro ⟨c,h,he⟩
        exact ⟨_,⟨c,h,rfl⟩,he⟩

/-- An injective rule encoding, valid for either shift convention.
The two masks are written as bit vectors. A pair of cells indexes a third bit. -/
def bits (X : Finset G) (c : Code G) :
    (↥X → Bool) × (↥X → Bool) × (↥X → ↥X → Bool) :=
  (fun i => decide (i.val ∈ c.1), fun i => decide (i.val ∈ c.2.1),
   fun i j => decide (i.val - j.val ∈ c.2.2))

theorem bits_injective {c d : Code G} (hc : Check X full c) (hd : Check X full d)
    (he : bits X c = bits X d) : c = d := by
  obtain ⟨ha,hb⟩ := union_subset_iff.mp hc.1
  obtain ⟨ha',hb'⟩ := union_subset_iff.mp hd.1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i
    by_cases h : i ∈ X
    · simpa [bits] using congrArg (fun p => p.1 ⟨i,h⟩) he
    · exact iff_of_false (fun hx => h (ha hx)) (fun hx => h (ha' hx))
  · ext i
    by_cases h : i ∈ X
    · simpa [bits] using congrArg (fun p => p.2.1 ⟨i,h⟩) he
    · exact iff_of_false (fun hx => h (hb hx)) (fun hx => h (hb' hx))
  · ext v
    by_cases h : v ∈ displacements X
    · obtain ⟨⟨i,j⟩,hh,rfl⟩ := mem_image.mp h
      obtain ⟨hi,hj⟩ := mem_product.mp hh
      simpa [bits] using congrArg (fun p => p.2.2 ⟨i,hi⟩ ⟨j,hj⟩) he
    · exact iff_of_false (fun hx => h (hc.2.1 hx)) (fun hx => h (hd.2.1 hx))

/-- Check the full-list condition by ranging over pairs of cells. -/
theorem full_check (h : Valid X A B T) (hs : A ∪ B ⊆ X) :
    T = fits X (A ∪ B) ↔
      ∀ i ∈ X, ∀ j ∈ X, shift (A ∪ B) (i-j) ⊆ X → i-j ∈ T := by
  constructor
  · intro ht i _ j _ hf
    exact ht.symm ▸ (fits_iff h.mask).mpr hf
  · intro hall
    refine Subset.antisymm (fun v hv => (fits_iff h.mask).mpr (h.fits _ hv)) ?_
    intro v hv
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp (fit_displacements hs h.mask hv)
    exact hall i (mem_product.mp hij).1 j (mem_product.mp hij).2 ((fits_iff h.mask).mp hv)

/-- This scan includes every entry, rule, displacement and prescribed cell.
It allows testing all n² displacements, also for rules with a smaller list. -/
theorem scan_size {C : Finset (Code G)} (hc : C.card ≤ min k (2^X.card)) :
    (X.powerset ×ˢ C ×ˢ X ×ˢ X ×ˢ X).card ≤ (2^X.card)^5 := by
  simp only [card_product,card_powerset]
  have hn : X.card ≤ 2^X.card := by
    have := n_le_two_pow X.card
    omega
  calc
    _ ≤ 2^X.card * (2^X.card * (2^X.card * (2^X.card * 2^X.card))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (hc.trans (min_le_right ..))
        (Nat.mul_le_mul hn (Nat.mul_le_mul hn hn)))
    _ = _ := by ring

end Grid.Certificate
