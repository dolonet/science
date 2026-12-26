import Grid.Recovery
import Mathlib.Tactic.Abel

/-!
# Appendix A. Proposition 15, reconstruction and validation

The two families of extremes determine a candidate without sorting. For each
nonempty colour, the origins of the copies are the same translate of the
shift set. Moving a single copy by the difference of two origins recovers
that colour in the frame anchored at the shift set. Normalizing the union
gives the prescribed representation, including cases with a missing colour.

The finite sets below describe inputs and outputs, not the RAM layout.
-/
namespace Grid.Recognition
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T U E : Finset G} {f L H : Finset (Finset G)}

noncomputable def lowerList (f : Finset (Finset G)) := by
  classical
  exact f.filter (Lower f)

noncomputable def upperList (X : Finset G) (f : Finset (Finset G)) := by
  classical
  exact (f.filter (fun E => ∀ D ∈ f, D.card ≤ E.card)).image (fun E => X \ E)

@[simp] theorem mem_lower : E ∈ lowerList f ↔ Lower f E := by
  classical
  simp only [lowerList,mem_filter]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

@[simp] theorem mem_upper : E ∈ upperList X f ↔ Upper X f E := by
  classical
  simp only [upperList,mem_image,mem_filter,Upper]
  constructor
  · rintro ⟨D,⟨hd,hc⟩,rfl⟩
    exact ⟨D,hd,rfl,hc⟩
  · rintro ⟨D,hd,rfl,hc⟩
    exact ⟨D,⟨hd,hc⟩,rfl⟩

theorem lists (h : Valid X A B T) :
    lowerList (table X A B T) = T.image (shift A) ∧
    upperList X (table X A B T) = T.image (shift B) :=
  ⟨by ext; rw [mem_lower,theorem1_lower h],
   by ext; rw [mem_upper,theorem1_upper h]⟩

theorem shifts_bound (h : Valid X A B T) : T.card ≤ X.card := by
  obtain ⟨a,ha⟩ := h.mask
  have he : T.image (fun v => a+v) ⊆ X := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact h.fits v hv (shifted ha v)
  have hc := card_le_card he
  rwa [card_image_of_injective _ (fun x y hxy => add_left_cancel hxy)] at hc

theorem lists_bound (h : Valid X A B T) :
    (lowerList (table X A B T)).card ≤ X.card ∧
    (upperList X (table X A B T)).card ≤ X.card := by
  rw [(lists h).1,(lists h).2]
  exact ⟨card_image_le.trans (shifts_bound h),card_image_le.trans (shifts_bound h)⟩

noncomputable def sample (L : Finset (Finset G)) : Finset G :=
  if h : L.Nonempty then h.choose else ∅

theorem sample_mem (h : L.Nonempty) : sample L ∈ L := by
  simpa [sample,h] using h.choose_spec

def origins (o : Anchor G) (L : Finset (Finset G)) := L.image o.loc

noncomputable def colour (o : Anchor G) (L : Finset (Finset G)) :=
  shift (sample L) (o.loc (origins o L) - o.loc (sample L))

noncomputable def recover (o : Anchor G) (L H : Finset (Finset G)) :
    Finset G × Finset G × Finset G :=
  let P := colour o L
  let Q := colour o H
  let D := if P = ∅ then H else L
  let v := o.loc (P ∪ Q)
  (shift P (-v),shift Q (-v), shift (o.norm (origins o D)) v)

theorem origins_shift (o : Anchor G) (hu : U.Nonempty) (T : Finset G) :
    origins o (T.image (shift U)) = shift T (o.loc U) := by
  unfold origins shift
  rw [image_image]
  apply image_congr
  intro v _
  exact (o.move U hu v).trans (add_comm _ _)

theorem colour_shift (o : Anchor G) (U : Finset G) (ht : T.Nonempty) :
    colour o (T.image (shift U)) = shift U (o.loc T) := by
  obtain ⟨v,_,he⟩ := mem_image.mp (sample_mem (ht.image (shift U)))
  unfold colour
  rw [← he,shift_shift]
  by_cases hu : U.Nonempty
  · rw [origins_shift o hu, o.move T ht, o.move U hu]
    congr 1
    abel
  · simp [not_nonempty_iff_eq_empty.mp hu]

theorem recover_exact (o : Anchor G) (h : Valid X A B T) (hn : o.loc (A ∪ B) = 0) :
    recover o (T.image (shift A)) (T.image (shift B)) = (A,B,T) := by
  have hd : o.norm (origins o
      (if shift A (o.loc T) = ∅ then T.image (shift B) else T.image (shift A))) = o.norm T := by
    by_cases ha : A.Nonempty
    · rw [if_neg (nonempty_shift.mpr ha).ne_empty,origins_shift o ha,o.norm_shift h.active]
    · have hA := not_nonempty_iff_eq_empty.mp ha
      have hb := h.mask
      rw [hA,empty_union] at hb
      rw [if_pos (by simp [hA]),origins_shift o hb,o.norm_shift h.active]
  dsimp only [recover]
  rw [colour_shift o A h.active,colour_shift o B h.active,hd,← shift_union,
      o.move _ h.mask,hn,zero_add]
  simp [Anchor.norm]

theorem recover_table (o : Anchor G) (h : Valid X A B T) (hn : o.loc (A ∪ B) = 0) :
    recover o (lowerList (table X A B T)) (upperList X (table X A B T)) = (A,B,T) := by
  rw [(lists h).1,(lists h).2]
  exact recover_exact o h hn

/-- Agreement outside the open interval of unprobed weights follows from
equality of both extreme lists. -/
theorem exterior (h : Valid X A B T) (hf : ∀ E ∈ f, E ⊆ X)
    (hl : lowerList f = T.image (shift A)) (hu : upperList X f = T.image (shift B))
    (hE : E ⊆ X) (hw : E.card ≤ A.card ∨ X.card - B.card ≤ E.card) :
    E ∈ f ↔ E ∈ table X A B T := by
  obtain ⟨v,hv⟩ := h.active
  have hlo : Lower f (shift A v) := by
    rw [← mem_lower,hl]
    exact mem_image_of_mem _ hv
  have hhi : Upper X f (shift B v) := by
    rw [← mem_upper,hu]
    exact mem_image_of_mem _ hv
  obtain ⟨F,hF,hc,hmax⟩ := hhi
  have hsize := congrArg Finset.card hc
  rw [shift_card,card_sdiff (hf F hF)] at hsize
  have hsize' : X.card - B.card = F.card := by
    have := card_le_card (hf F hF)
    omega
  have loweq (D : Finset G) : Lower f D ↔ Lower (table X A B T) D := by
    rw [← mem_lower,hl,theorem1_lower h]
  have hieq (D : Finset G) : Upper X f D ↔ Upper X (table X A B T) D := by
    rw [← mem_upper,hu,theorem1_upper h]
  rcases hw with hw|hw
  · constructor
    · intro he
      apply ((loweq E).mp _).1
      refine ⟨he, fun D hd => hw.trans ?_⟩
      simpa using hlo.2 D hd
    · intro he
      exact ((loweq E).mpr ⟨he, fun D hd => hw.trans (((theorem1_weights h).2.2 D hd).1)⟩).1
  · constructor
    · intro he
      have top : Upper X f (X \ E) :=
        ⟨E,he,rfl,fun D hd => (hmax _ hd).trans (hsize' ▸ hw)⟩
      obtain ⟨D,hd,heq,_⟩ := (hieq _).mp top
      have eq := congrArg (fun U => X \ U) heq
      dsimp only at eq
      rw [Finset.sdiff_sdiff_eq_self hE, Finset.sdiff_sdiff_eq_self (mem_table.mp hd).1] at eq
      rwa [eq]
    · intro he
      have top : Upper X (table X A B T) (X \ E) :=
        ⟨E,he,rfl,fun D hd => (((theorem1_weights h).2.2 D hd).2).trans hw⟩
      obtain ⟨D,hd,heq,_⟩ := (hieq _).mpr top
      have eq := congrArg (fun U => X \ U) heq
      dsimp only at eq
      rw [Finset.sdiff_sdiff_eq_self hE, Finset.sdiff_sdiff_eq_self (hf D hd)] at eq
      rwa [eq]

/-- The extra predicate is used for full shift lists and rectangular masks. -/
def Recognized (o : Anchor G) (X : Finset G) (f : Finset (Finset G))
    (restriction : Finset G → Finset G → Finset G → Prop) : Prop :=
  ∃ A B T, Valid X A B T ∧ o.loc (A ∪ B) = 0 ∧ restriction A B T ∧ f = table X A B T

def verify (o : Anchor G) (X : Finset G) (f : Finset (Finset G))
    (restriction : Finset G → Finset G → Finset G → Prop) : Prop :=
  let L := lowerList f
  let H := upperList X f
  let (A,B,T) := recover o L H
  L.card ≤ X.card ∧ H.card ≤ X.card ∧ Valid X A B T ∧ o.loc (A ∪ B) = 0 ∧
    restriction A B T ∧ L = T.image (shift A) ∧ H = T.image (shift B) ∧
    ∀ E ⊆ X, A.card < E.card → E.card < X.card - B.card → (E ∈ f ↔ Grid.Search A B T E)

theorem recognition_correct (o : Anchor G) (hf : ∀ E ∈ f, E ⊆ X)
    (r : Finset G → Finset G → Finset G → Prop) :
    verify o X f r ↔ Recognized o X f r := by
  unfold verify
  dsimp only
  constructor
  · generalize recover o (lowerList f) (upperList X f) = C
    obtain ⟨A,B,T⟩ := C
    rintro ⟨_,_,h,hn,hr,hl,hu,hi⟩
    refine ⟨A,B,T,h,hn,hr,?_⟩
    ext E
    by_cases hs : E ⊆ X
    · by_cases hw : E.card ≤ A.card ∨ X.card - B.card ≤ E.card
      · exact exterior h hf hl hu hs hw
      · rw [mem_table,and_iff_right hs]
        exact hi E hs (lt_of_not_ge (fun h => hw (Or.inl h))) (lt_of_not_ge (fun h => hw (Or.inr h)))
    · exact iff_of_false (fun he => hs (hf _ he)) (fun he => hs (mem_table.mp he).1)
  · rintro ⟨A,B,T,h,hn,hr,rfl⟩
    rw [recover_table o h hn]
    exact ⟨(lists_bound h).1,(lists_bound h).2,h,hn,hr,(lists h).1,(lists h).2,fun E hs _ _ =>
      mem_table.trans (and_iff_right hs)⟩

end Grid.Recognition

