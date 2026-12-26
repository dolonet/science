import Grid.Shapes

/-! Partition by normalized black shape. For fixed allowed shifts S the
possible offsets form the dual fitting set: S + x ⊆ X. -/
namespace Grid
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T U V S P Q E : Finset G} {v : G} {f : Finset (Finset G)}
variable {o : Anchor G}

theorem dual_fits (ht : T.Nonempty) :
    A ⊆ fits X T ↔ ∀ v ∈ T, shift A v ⊆ X := by
  constructor
  · intro h v hv x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    simpa [add_comm] using ((fits_iff ht).mp (h ha) (shifted hv a))
  · intro h x hx
    apply (fits_iff ht).mpr
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    simpa [add_comm] using (h v hv (shifted hx v))

theorem dual_subset (ht : T.Nonempty) (ha : A.Nonempty) :
    T ⊆ fits X A ↔ A ⊆ fits X T := by
  rw [dual_fits ht,subset_iff]
  simp [fits_iff ha]

noncomputable def whites (X A T : Finset G) :=
  (fits X T \ A).powerset.image (fun B => table X A B T)

theorem white_valid_iff (ht : T.Nonempty) (ha : A.Nonempty) (hs : T ⊆ fits X A) :
    B ⊆ fits X T \ A ↔ Valid X A B T := by
  have ab := (dual_subset ht ha).mp hs
  constructor
  · intro h
    refine ⟨disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp (h hz)).2 hy,
      ha.mono (subset_union_left ..),ht, (dual_fits ht).mp ?_⟩
    exact union_subset ab (fun _ hx => (mem_sdiff.mp (h hx)).1)
  · intro h x hx
    exact mem_sdiff.mpr ⟨(dual_fits ht).mpr (fun _ hv => h.white hv) hx,
      disjoint_left.mp h.sep.symm hx⟩

theorem mem_whites (ht : T ∈ subsets (fits X A)) (ha : A.Nonempty) :
    f ∈ whites X A T ↔ ∃ B, Valid X A B T ∧ f = table X A B T := by
  obtain ⟨ne,sub⟩ := mem_subsets.mp ht
  simp only [whites,mem_image,mem_powerset,white_valid_iff ne ha sub,eq_comm (a:=f)]

theorem black_unique (ha : A ∈ shapes o X) (hp : P ∈ shapes o X)
    (h : Valid X A B T) (k : Valid X P Q S) (e : table X A B T = table X P Q S) :
    A = P ∧ B = Q ∧ T = S := by
  obtain ⟨z,rfl,rfl,et⟩ := table_alignment o h k e
  have ee := (mem_shapes.mp hp).2.1
  rw [o.move _ (mem_shapes.mp ha).1, (mem_shapes.mp ha).2.1,zero_add] at ee
  simpa [ee] using et

theorem card_whites (ha : A ∈ shapes o X) (ht : T ∈ subsets (fits X A)) :
    (whites X A T).card = 2 ^ ((fits X T).card - A.card) := by
  obtain ⟨hne,hs⟩ := mem_subsets.mp ht
  have na := (mem_shapes.mp ha).1
  unfold whites
  rw [card_image_of_injOn,card_powerset,card_sdiff ((dual_subset hne na).mp hs)]
  intro B hB Q hQ eq
  have val := fun {R : Finset G} (hr : R ∈ (fits X T \ A).powerset) =>
    (white_valid_iff hne na hs).mp (mem_powerset.mp hr)
  exact (black_unique ha ha (val hB) (val hQ) eq).2.1

theorem disj_whites (ha : A ∈ shapes o X) (hp : P ∈ shapes o X)
    (ht : T ∈ subsets (fits X A)) (hs : S ∈ subsets (fits X P))
    (hne : A ≠ P ∨ T ≠ S) : Disjoint (whites X A T) (whites X P S) := by
  apply disjoint_left.mpr
  intro f h k
  obtain ⟨B,hv,rfl⟩ := (mem_whites ht (mem_shapes.mp ha).1).mp h
  obtain ⟨Q,kv,e⟩ := (mem_whites hs (mem_shapes.mp hp).1).mp k
  obtain ⟨rfl,_,rfl⟩ := black_unique ha hp hv kv e
  simp at hne

noncomputable def good (X : Finset G) : Finset (Finset (Finset G)) := by
  classical
  exact (searches X).filter (Dictionary X)

theorem mem_good : f ∈ good X ↔ IsSearch X f ∧ Dictionary X f := by
  classical
  simp [good]

theorem full_choice (ha : A ∈ shapes o X) : fits X A ∈ subsets (fits X A) :=
  mem_subsets.mpr ⟨(mem_shapes.mp ha).2.2,Subset.rfl⟩


theorem good_as_union (o : Anchor G) (X : Finset G) :
    good X = (shapes o X).biUnion (fun A => whites X A (fits X A)) := by
  ext f
  rw [mem_good,mem_biUnion]
  constructor
  · rintro ⟨⟨A,B,T,h,rfl⟩,hd⟩
    obtain ⟨ha,rfl⟩ := (theorem4_simple o h).mp hd
    let z := -o.loc A
    have hs : shift A z ∈ shapes o X := mem_shapes.mpr
      ⟨nonempty_shift.mpr ha,o.loc_norm ha,by rw [fits_shift ha];exact nonempty_shift.mpr h.active⟩
    refine ⟨_,hs,(mem_whites (full_choice hs) (mem_shapes.mp hs).1).mpr ⟨shift B z,?_⟩⟩
    rw [fits_shift ha]
    exact ⟨h.rebase z,(rebase_table ..).symm⟩
  · rintro ⟨A,ha,hh⟩
    have na := (mem_shapes.mp ha).1
    obtain ⟨B,h,rfl⟩ := (mem_whites (full_choice ha) na).mp hh
    exact ⟨⟨_,_,_,h,rfl⟩,(theorem4_simple o h).mpr ⟨na,rfl⟩⟩

theorem window_count_good (o : Anchor G) (X : Finset G) :
    (good X).card = ∑ A ∈ shapes o X, 2^((fits X (fits X A)).card - A.card) := by
  rw [good_as_union o,card_biUnion (fun _ ha _ hp hne =>
    disj_whites ha hp (full_choice ha) (full_choice hp) (Or.inl hne))]
  exact sum_congr rfl fun _ ha => card_whites ha (full_choice ha)

def figures (o : Anchor G) (X : Finset G) := (shapes o X).image (figure X)

theorem figure_eq (hu : U.Nonempty) (z : G) : figure X (shift U z) = figure X U := by
  ext E
  rw [mem_figure (nonempty_shift.mpr hu),mem_figure hu]
  constructor
  · rintro ⟨hs,v,rfl⟩
    exact ⟨hs,z+v,(shift_shift ..).symm⟩
  · rintro ⟨hs,v,rfl⟩
    exact ⟨hs,v-z,by simp [add_comm]⟩

theorem figure_inter (ha : A ∈ shapes o X) (hp : P ∈ shapes o X)
    (h : E ∈ figure X A) (k : E ∈ figure X P) : A = P := by
  obtain ⟨ne,na,_⟩ := mem_shapes.mp ha
  obtain ⟨np,nq,_⟩ := mem_shapes.mp hp
  obtain ⟨_,a,rfl⟩ := (mem_figure ne).mp h
  obtain ⟨_,b,e⟩ := (mem_figure np).mp k
  have eq := congrArg o.loc e
  rw [o.move _ ne,o.move _ np,na,nq,zero_add,zero_add] at eq
  subst b
  simpa using (shift_eq_iff.mp e).symm

theorem window_count_figures (o : Anchor G) (X : Finset G) :
    (figures o X).card = (shapes o X).card := by
  apply card_image_of_injOn
  intro A ha P hp e
  obtain ⟨v,hv⟩ := (mem_shapes.mp ha).2.2
  have hv' : shift A v ∈ figure X A := mem_image_of_mem _ hv
  exact figure_inter ha hp hv' (e ▸ hv')

end Grid

