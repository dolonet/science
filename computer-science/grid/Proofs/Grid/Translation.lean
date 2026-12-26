import Grid.Basic

/-! Translation of supports, and a section of the translation action. -/
namespace Grid
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {U V X A B T : Finset G} {x v w : G}

@[simp] theorem mem_shift : x ∈ shift U v ↔ x - v ∈ U := by
  simp only [shift, mem_image, ← eq_sub_iff_add_eq]
  simp

theorem shifted (h : x ∈ U) (v : G) : x + v ∈ shift U v := mem_image_of_mem _ h

@[simp] theorem shift_card (U : Finset G) (v : G) : (shift U v).card = U.card :=
  card_image_of_injective _ (fun _ _ h => add_right_cancel h)

@[simp] theorem shift_zero (U : Finset G) : shift U 0 = U := by ext; simp

@[simp] theorem empty_shift (v : G) : shift ∅ v = ∅ := by ext; simp

@[simp] theorem nonempty_shift : (shift U v).Nonempty ↔ U.Nonempty := by
  simp only [← card_pos, shift_card]

@[simp] theorem shift_shift (U : Finset G) (v w : G) :
    shift (shift U v) w = shift U (v + w) := by
  simp [shift, image_image, Function.comp_def, add_assoc]

theorem shift_union (U V : Finset G) (v : G) : shift (U ∪ V) v = shift U v ∪ shift V v :=
  image_union _ _

theorem shift_subset (h : U ⊆ V) (w : G) : shift U w ⊆ shift V w := image_subset_image h

theorem shift_disjoint (h : Disjoint U V) (w : G) : Disjoint (shift U w) (shift V w) :=
  disjoint_left.mpr fun _ hu hv => disjoint_left.mp h (mem_shift.mp hu) (mem_shift.mp hv)

theorem shift_subset_iff : shift U v ⊆ V ↔ U ⊆ shift V (-v) := by
  constructor
  · intro h x hx
    simpa using show x + v ∈ V from h (shifted hx v)
  · intro h x hx
    simpa using h (mem_shift.mp hx)

theorem shift_eq_iff : shift U v = V ↔ U = shift V (-v) := by
  constructor
  · rintro rfl
    simp
  · rintro rfl
    simp

theorem Valid.black (h : Valid X A B T) (hv : v ∈ T) : shift A v ⊆ X :=
  (shift_subset (subset_union_left _ _) v).trans (h.fits _ hv)

theorem Valid.white (h : Valid X A B T) (hv : v ∈ T) : shift B v ⊆ X :=
  (shift_subset (subset_union_right _ _) v).trans (h.fits _ hv)

theorem Valid.swap (h : Valid X A B T) : Valid X B A T :=
  ⟨h.sep.symm, by rw [union_comm]; exact h.mask, h.active, fun v hv => by
    rw [union_comm]; exact h.fits v hv⟩

/-- An equivariant origin. No value is prescribed for the empty set. -/
structure Anchor (G : Type) [AddCommGroup G] [DecidableEq G] where
  loc : Finset G → G
  move : ∀ U : Finset G, U.Nonempty → ∀ v, loc (shift U v) = loc U + v

theorem Anchor.free (o : Anchor G) (hu : U.Nonempty) : Function.Injective (shift U) := by
  intro v w h
  have he := congrArg o.loc h
  rw [o.move _ hu, o.move _ hu] at he
  exact add_left_cancel he

def Anchor.norm (o : Anchor G) (U : Finset G) := shift U (-o.loc U)

@[simp] theorem Anchor.loc_norm (o : Anchor G) (hu : U.Nonempty) : o.loc (o.norm U) = 0 := by
  rw [Anchor.norm, o.move _ hu, add_neg_self]

theorem Anchor.norm_shift (o : Anchor G) (hu : U.Nonempty) (v : G) :
    o.norm (shift U v) = o.norm U := by
  rw [Anchor.norm, o.move _ hu, shift_shift, neg_add_rev, ← add_assoc, add_neg_self, zero_add]
  rfl

theorem Anchor.same (o : Anchor G) (hu : U.Nonempty) :
    o.norm U = o.norm V ↔ ∃ z, shift U z = V := by
  constructor
  · intro h
    exact ⟨-o.loc U + o.loc V, by rw [← shift_shift]; change shift (o.norm U) _ = _
                                  rw [h]; simp [Anchor.norm]⟩
  · rintro ⟨z,rfl⟩
    exact (o.norm_shift hu _).symm

/-- On integer vectors take each coordinate minimum separately. -/
def low {ι : Type} (U : Finset (ι → ℤ)) (i : ι) : ℤ :=
  if h : (U.image (fun u => u i)).Nonempty then (U.image (fun u => u i)).min' h else 0

theorem low_spec {ι : Type} {U : Finset (ι → ℤ)} (hu : U.Nonempty) (i : ι) :
    (∃ x ∈ U, x i = low U i) ∧ (∀ x ∈ U, low U i ≤ x i) := by
  have h : (U.image (fun u => u i)).Nonempty := hu.image _
  unfold low
  rw [dif_pos h]
  exact ⟨mem_image.mp (min'_mem _ _), fun x hx => min'_le _ _ (mem_image_of_mem _ hx)⟩

def axes (ι : Type) [Fintype ι] : Anchor (ι → ℤ) where
  loc := low
  move U hu v := by
    funext i
    obtain ⟨⟨a,ha,ea⟩, la⟩ := low_spec hu i
    obtain ⟨⟨b,hb,eb⟩, lb⟩ := low_spec (nonempty_shift.mpr hu : (shift U v).Nonempty) i
    have l := la _ (mem_shift.mp hb)
    have r := lb _ (shifted ha v)
    simp only [Pi.sub_apply, Pi.add_apply] at l r ⊢
    omega

end Grid

