import Grid.ComplexityScreens

/-!
# Theorem 16. A polynomial list of candidate searches

Take one positive support and one negative support from the input DNF.
The allowed shifts are exactly those displacements at which each shifted
support occurs on its own side of an input term. This is a candidate for
every pair of terms. For a real search one pair is a translated copy of
the template, by extremality. For that pair, matching sizes force the
supports to be extremal, so that the list of shifts is exact.

This version avoids choosing a canonical origin in the verifier. Its
certificate uses at most one disagreeing image per pair of terms.
-/

namespace Grid.SuccinctCost
open Finset Succinct Recognition
open Isolation (Term)
open Complexity (Mode)

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T U E : Finset G} {D : Finset (Term G)}
variable {a b : Term G}

def occurs (D : Finset (Term G)) (A B : Finset G) (z : G) :=
  (∃ t ∈ D, shift A z = t.pos) ∧ (∃ t ∈ D, shift B z = t.neg)

def starts (X : Finset G) (D : Finset (Term G)) (A B : Finset G) :=
  (displacements X).filter (fun z =>
    (∃ t ∈ D, shift A z = t.pos) ∧ (∃ t ∈ D, shift B z = t.neg))

def modeOK (X : Finset G) (m : Mode) (U T : Finset G) : Prop :=
  match m with
  | .R => True
  | .S => T = fits X U
  | .I => T = fits X U ∧ fits X (fits X U) = U

def admissible (X : Finset G) (m : Mode) (D : Finset (Term G)) (A B : Finset G) :=
  (A.Nonempty ∨ B.Nonempty) ∧ Disjoint A B ∧ modeOK X m (A ∪ B) (starts X D A B)

theorem mem_disp {z : G} :
    z ∈ displacements X ↔ ∃ x ∈ X, ∃ y ∈ X, x-y = z := by
  simp only [displacements,mem_image,mem_product]
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,e⟩
    exact ⟨x,hx,y,hy,e⟩
  · rintro ⟨x,hx,y,hy,e⟩
    exact ⟨(x,y),⟨hx,hy⟩,e⟩

theorem union_ne : (A ∪ B).Nonempty ↔ A.Nonempty ∨ B.Nonempty := by
  constructor
  · rintro ⟨x,hx⟩
    exact (mem_union.mp hx).imp (fun h => ⟨x,h⟩) (fun h => ⟨x,h⟩)
  · exact fun h => h.elim (fun a => a.mono (subset_union_left ..))
      (fun b => b.mono (subset_union_right ..))

theorem fit_disp (hs : U ⊆ X) (hu : U.Nonempty) {z : G} (hz : z ∈ fits X U) :
    z ∈ displacements X := by
  obtain ⟨a,ha⟩ := hu
  exact mem_disp.mpr ⟨a+z,(fits_iff ⟨a,ha⟩).mp hz (shifted ha z),a,hs ha,by simp [add_comm]⟩

theorem mem_starts {z : G} : z ∈ starts X D A B ↔ z ∈ displacements X ∧ occurs D A B z :=
  mem_filter

theorem starts_fit (hc : Clean X D) {z : G} (hz : z ∈ starts X D A B) :
    shift (A ∪ B) z ⊆ X := by
  obtain ⟨_,⟨t,ht,ep⟩,s,hs,en⟩ := mem_starts.mp hz
  rw [shift_union,ep,en]
  exact union_subset (hc _ ht).1 (hc _ hs).2.1

theorem candidate_valid (hc : Clean X D) (ha : a ∈ D) (hb : b ∈ D) {m : Mode}
    (h : admissible X m D a.pos b.neg) :
    Valid X a.pos b.neg (starts X D a.pos b.neg) := by
  have ne := union_ne.mpr h.1
  have sub := union_subset (hc _ ha).1 (hc _ hb).2.1
  have hz : (0:G) ∈ fits X (a.pos ∪ b.neg) := (fits_iff ne).mpr (by rwa [shift_zero])
  exact ⟨h.2.1,ne,⟨0,mem_starts.mpr ⟨fit_disp sub ne hz,
    ⟨a,ha,shift_zero _⟩,⟨b,hb,shift_zero _⟩⟩⟩,fun _ => starts_fit hc⟩

theorem mode_shift {m : Mode} (h : Valid X A B T) (z : G) (hm : modeOK X m (A ∪ B) T) :
    modeOK X m (shift A z ∪ shift B z) (shift T (-z)) := by
  rw [← shift_union]
  have hf := h.active.mono h.allowed
  cases m with
  | R => trivial
  | S => rw [modeOK,fits_shift h.mask,show T = _ from hm]
  | I =>
    obtain ⟨he,hc⟩ := hm
    rw [modeOK,fits_shift h.mask,fits_shift hf,neg_neg,hc,he]
    exact ⟨rfl,rfl⟩

theorem smaller_to_extreme {side : Term G → Finset G} {a s : Term G} {z : G}
    (_ha : a ∈ D) (hp : ∀ t ∈ D, (side a).card ≤ (side t).card)
    (hs : s ∈ D) (e : shift (side a) z = side s) :
    shift (side a) z ∈ lightest D side := by
  rw [e,mem_lightest]
  exact ⟨s,hs,rfl,fun t ht => by rw [← e,shift_card]; exact hp t ht⟩

theorem chosen_pair (o : Anchor G) (hc : Clean X D) (hv : Valid X A B T) (eq : models X D = table X A B T)
    {u : G} (hu : u ∈ T) :
    ∃ a ∈ D, ∃ b ∈ D, a.pos = shift A u ∧ b.neg = shift B u ∧
      starts X D a.pos b.neg = shift T (-u) := by
  have el : lightest D Term.pos = T.image (shift A) :=
    (lower_from_terms hc).symm.trans (eq.symm ▸ (lists hv).1)
  have eu : lightest D Term.neg = T.image (shift B) :=
    (upper_from_terms hc).symm.trans (eq.symm ▸ (lists hv).2)
  obtain ⟨a,ha,ea,pa⟩ := (mem_lightest D Term.pos).mp
    (el.symm ▸ (mem_image_of_mem (shift A) hu))
  obtain ⟨b,hb,eb,pb⟩ := (mem_lightest D Term.neg).mp
    (eu.symm ▸ (mem_image_of_mem (shift B) hu))
  refine ⟨a,ha,b,hb,ea,eb,?_⟩
  ext z
  rw [mem_starts,mem_shift,sub_neg_eq_add,add_comm z u]
  constructor
  · rintro ⟨_,⟨s,hs,es⟩,t,ht,et⟩
    have ep := smaller_to_extreme (side:=Term.pos) ha pa hs es
    have en := smaller_to_extreme (side:=Term.neg) hb pb ht et
    rw [el,ea,shift_shift] at ep
    rw [eu,eb,shift_shift] at en
    rcases union_ne.mp hv.mask with hp|hn
    · obtain ⟨v,hv,ev⟩ := mem_image.mp ep
      exact (o.free hp ev) ▸ hv
    · obtain ⟨v,hv,ev⟩ := mem_image.mp en
      exact (o.free hn ev) ▸ hv
  · intro hm
    rw [ea,eb,occurs,shift_shift,shift_shift]
    have ep : shift A (u+z) ∈ lightest D Term.pos := by rw [el];exact mem_image_of_mem _ hm
    have en : shift B (u+z) ∈ lightest D Term.neg := by rw [eu];exact mem_image_of_mem _ hm
    obtain ⟨s,hs,es,_⟩ := (mem_lightest _ _).mp ep
    obtain ⟨t,ht,et,_⟩ := (mem_lightest _ _).mp en
    have hz : z ∈ fits X (shift (A ∪ B) u) := by
      rw [fits_shift hv.mask,mem_shift,sub_neg_eq_add,add_comm]
      exact hv.allowed hm
    exact ⟨fit_disp (hv.fits _ hu) (nonempty_shift.mpr hv.mask) hz,
      ⟨s,hs,es.symm⟩,⟨t,ht,et.symm⟩⟩

end Grid.SuccinctCost

