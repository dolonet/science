import Grid.UniformLimitsCombined

/-! A finite window mapped through an injective additive coordinate map
and then translated. Supports, placements and fitting shifts use the
same map with the appropriate origins. -/
namespace Grid.UniformTransport
open Finset
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

structure Embedding (G H : Type) [AddCommGroup G] [AddCommGroup H] where
  hom : G →+ H
  injective : Function.Injective hom

namespace Embedding
variable (e : Embedding G H)

def affine (a : H) : G ↪ H where
  toFun x := e.hom x+a
  inj' := fun _ _ h => e.injective (add_right_cancel h)

def push (a : H) (S : Finset G) : Finset H := S.map (e.affine a)

def supports (a : H) : Finset G ↪ Finset H :=
  ⟨e.push a,Finset.map_injective _⟩

def tables (a : H) (F : Finset (Finset G)) : Finset (Finset H) := F.map (e.supports a)

def families (a : H) (F : Finset (Finset (Finset G))) : Finset (Finset (Finset H)) :=
  F.map ⟨e.tables a,Finset.map_injective _⟩

@[simp] theorem mem_push {a : H} {S : Finset G} {y : H} :
    y ∈ e.push a S ↔ ∃ x ∈ S, e.hom x+a = y := Finset.mem_map

@[simp] theorem push_card (a : H) (S : Finset G) : (e.push a S).card = S.card :=
  card_map _

@[simp] theorem push_empty (a : H) : e.push a ∅ = ∅ := rfl
@[simp] theorem push_nonempty {a : H} {S : Finset G} : (e.push a S).Nonempty ↔ S.Nonempty :=
  Finset.map_nonempty
@[simp] theorem push_subset {a : H} {S T : Finset G} : e.push a S ⊆ e.push a T ↔ S ⊆ T :=
  Finset.map_subset_map
@[simp] theorem push_disjoint {a : H} {S T : Finset G} :
    Disjoint (e.push a S) (e.push a T) ↔ Disjoint S T :=
  Finset.disjoint_map _
@[simp] theorem push_union (a : H) (S T : Finset G) :
    e.push a (S ∪ T) = e.push a S ∪ e.push a T := Finset.map_union ..

theorem of_range (a : H) (S : Finset H) (h : ∀ y ∈ S, ∃ x, e.hom x+a = y) :
    ∃ U, e.push a U = S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,rfl⟩
  | @insert y S _hy ih =>
    obtain ⟨U,hu⟩ := ih (fun z hz => h z (mem_insert_of_mem hz))
    obtain ⟨x,hx⟩ := h y (mem_insert_self _ _)
    refine ⟨insert x U,?_⟩
    rw [push,Finset.map_insert,show e.affine a x = y from hx,← push,hu]

theorem of_subset {a : H} {S : Finset H} {X : Finset G} (h : S ⊆ e.push a X) :
    ∃ U ⊆ X, e.push a U = S := by
  obtain ⟨U,rfl⟩ := e.of_range a S (fun y hy => by
    obtain ⟨x,_,hx⟩ := (e.mem_push.mp (h hy))
    exact ⟨x,hx⟩)
  exact ⟨U,e.push_subset.mp h,rfl⟩

theorem shift_push (a b : H) (S : Finset G) (z : G) :
    shift (e.push a S) (e.hom z+b-a) = e.push b (shift S z) := by
  ext y
  simp only [shift,mem_image,mem_push]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x+z,⟨x,hx,rfl⟩,by rw [map_add]; abel⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨e.hom x+a,⟨x,hx,rfl⟩,by rw [map_add]; abel⟩

theorem fit_range {a b : H} {U X : Finset G} (hU : U.Nonempty) {z : H}
    (h : shift (e.push a U) z ⊆ e.push b X) : ∃ t, e.hom t+(b-a) = z := by
  obtain ⟨x,hx⟩ := hU
  have he : e.hom x+a+z ∈ e.push b X := h (shifted (e.mem_push.mpr ⟨x,hx,rfl⟩) z)
  obtain ⟨y,_,hy⟩ := e.mem_push.mp he
  refine ⟨y-x,?_⟩
  rw [map_sub]
  rw [show e.hom y-e.hom x+(b-a) = e.hom y+b-(e.hom x+a) by abel,hy]
  abel

theorem fits_push (a b : H) (X U : Finset G) (hu : U.Nonempty) :
    fits (e.push b X) (e.push a U) = e.push (b-a) (fits X U) := by
  ext z
  rw [fits_iff (e.push_nonempty.mpr hu),mem_push]
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := e.fit_range hu h
    rw [← add_sub_assoc,e.shift_push,e.push_subset] at h
    exact ⟨t,(fits_iff hu).mpr h,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    rw [← add_sub_assoc,e.shift_push,e.push_subset]
    exact (fits_iff hu).mp ht

theorem mem_tables {a : H} {F : Finset (Finset G)} {V : Finset H} :
    V ∈ e.tables a F ↔ ∃ U ∈ F, e.push a U = V := Finset.mem_map

theorem push_mem_tables {a : H} {F : Finset (Finset G)} {U : Finset G} :
    e.push a U ∈ e.tables a F ↔ U ∈ F := Finset.mem_map' _

theorem valid_push {a b : H} {X A B T : Finset G} :
    Valid (e.push b X) (e.push a A) (e.push a B) (e.push (b-a) T) ↔ Valid X A B T := by
  constructor
  · intro h
    have hm := h.mask
    rw [← e.push_union,e.push_nonempty] at hm
    refine ⟨e.push_disjoint.mp h.sep,hm,e.push_nonempty.mp h.active,?_⟩
    intro z hz
    have hh := h.fits _ (e.mem_push.mpr ⟨z,hz,rfl⟩)
    rwa [← e.push_union,← add_sub_assoc,e.shift_push,e.push_subset] at hh
  · intro h
    refine ⟨e.push_disjoint.mpr h.sep,?_,e.push_nonempty.mpr h.active,?_⟩
    · rw [← e.push_union,e.push_nonempty]
      exact h.mask
    intro z hz
    obtain ⟨t,ht,rfl⟩ := e.mem_push.mp hz
    rw [← e.push_union,← add_sub_assoc,e.shift_push,e.push_subset]
    exact h.fits _ ht

theorem table_push (a b : H) (X A B T : Finset G) :
    table (e.push b X) (e.push a A) (e.push a B) (e.push (b-a) T) =
      e.tables b (table X A B T) := by
  ext U
  rw [mem_tables]
  constructor
  · intro hU
    obtain ⟨hU, ⟨z,hz,ha,hb⟩⟩ := mem_table.mp hU
    obtain ⟨V,hV,rfl⟩ := e.of_subset hU
    obtain ⟨t,ht,rfl⟩ := e.mem_push.mp hz
    simp only [← add_sub_assoc,e.shift_push,e.push_subset,e.push_disjoint] at ha hb
    exact ⟨V,mem_table.mpr ⟨hV,t,ht,ha,hb⟩,rfl⟩
  · rintro ⟨V,hV,rfl⟩
    obtain ⟨hV,⟨t,ht,ha,hb⟩⟩ := mem_table.mp hV
    refine mem_table.mpr ⟨e.push_subset.mpr hV,_,e.mem_push.mpr ⟨t,ht,rfl⟩,?_⟩
    simp only [Matches,← add_sub_assoc,e.shift_push,e.push_subset,e.push_disjoint]
    exact ⟨ha,hb⟩

end Embedding
end Grid.UniformTransport
