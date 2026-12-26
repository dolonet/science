import Grid.ComplexityGridProbes
import Grid.ComplexityTests
import Grid.Enumeration

/-! # Appendix A. The three rectangular classes from the counting argument -/
namespace Grid.Recognition
open Finset
open Complexity (Mode)

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {f : Finset (Finset G)}

theorem family_iff (o : Anchor G) (b : Bool) :
    Recognized o X f (fun A B T => b = true → T = fits X (A ∪ B)) ↔
      f ∈ (if b then fullSearches X else searches X) := by
  constructor
  · rintro ⟨A,B,T,h,_,hr,rfl⟩
    exact (mem_family b).mpr ⟨A,B,T,h,rfl,hr⟩
  · rw [family_masks o X,mem_biUnion]
    rintro ⟨D,hd,hf⟩
    obtain ⟨⟨A,T⟩,hm,rfl⟩ := mem_image.mp hf
    obtain ⟨ha,ht⟩ := mem_product.mp hm
    have hu := Finset.union_sdiff_of_subset (mem_powerset.mp ha)
    refine ⟨_,_,_,mask_valid hd ht ha,?_,?_,rfl⟩
    · rw [hu]
      exact (mem_shapes.mp hd).2.1
    · rintro rfl
      rw [hu]
      exact mem_singleton.mp ht

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ι → ℤ} {A B T : Finset (ι → ℤ)} {g : Finset (Finset (ι → ℤ))}

noncomputable def family (n : ι → ℤ) : Mode → Finset (Finset (Finset (ι → ℤ)))
  | .R => searches (screen n)
  | .S => fullSearches (screen n)
  | .I => patches n

def require (n : ι → ℤ) : Mode → Restriction (ι → ℤ)
  | .R => fun _ _ _ => True
  | .S => fun A B T => T = fits (screen n) (A ∪ B)
  | .I => fun A B T => T = fits (screen n) (A ∪ B) ∧ A ∪ B = box (sides (A ∪ B))

theorem normalized_family (mode : Mode) :
    Recognized (axes ι) (screen n) g (require n mode) ↔ g ∈ family n mode := by
  cases mode with
  | R => simpa [family,require] using (family_iff (X:=screen n) (f:=g) (axes ι) false)
  | S => simpa [family,require] using (family_iff (X:=screen n) (f:=g) (axes ι) true)
  | I =>
    rw [family,patches,mem_biUnion,require]
    constructor
    · rintro ⟨A,B,T,h,hn,⟨ht,hb⟩,rfl⟩
      have hd : A ∪ B ∈ shapes (axes ι) (screen n) :=
        mem_shapes.mpr ⟨h.mask,hn,h.active.mono h.allowed⟩
      refine ⟨_,shape_bounds hd,?_⟩
      rw [← hb]
      have he : (A ∪ B) \ A = B := by
        ext i
        simp only [mem_sdiff,mem_union]
        exact ⟨fun u => u.1.resolve_left u.2,
          fun u => ⟨Or.inr u,disjoint_left.mp h.sep.symm u⟩⟩
      refine mem_image.mpr ⟨(A,T),mem_product.mpr ⟨mem_powerset.mpr (subset_union_left ..),
        mem_singleton.mpr ht⟩,?_⟩
      change table _ A ((A ∪ B) \ A) T = _
      rw [he]
    · rintro ⟨s,hs,h⟩
      obtain ⟨⟨A,T⟩,hm,rfl⟩ := mem_image.mp h
      obtain ⟨ha,ht⟩ := mem_product.mp hm
      have he := Finset.union_sdiff_of_subset (mem_powerset.mp ha)
      have hd := box_in_shapes hs
      refine ⟨_,_,_,mask_valid hd ht ha,?_,?_,rfl⟩
      · rw [he]
        exact (mem_shapes.mp hd).2.1
      · dsimp only at he ⊢
        rw [he, (masks_iff.mp (box_mem hs)).2.2]
        exact ⟨mem_singleton.mp ht,rfl⟩

theorem norm_screen (hx : (screen n).Nonempty) : (axes ι).norm (screen n) = box n := by
  have he : (axes ι).loc (screen n) = 1 := by
    change low (screen n) = 1
    funext i
    obtain ⟨⟨a,ha,e⟩,hle⟩ := low_spec hx i
    exact le_antisymm (hle _ (rect_ends hx).1) (e ▸ (mem_screen.mp ha i).1)
  ext a
  rw [Anchor.norm,he,mem_shift,mem_screen,box,mem_rect]
  apply forall_congr'
  intro i
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.neg_apply, Pi.one_apply]
  omega

theorem classes_admit (hx : (screen n).Nonempty) (mode : Mode) :
    AdmitsScreen (axes ι) (screen n) (require n mode) := by
  cases mode with
  | R => exact fun _ _ _ => trivial
  | S => exact admits_full _ hx
  | I =>
    apply admits_patch _ hx (fun D => D = box (sides D))
    rw [norm_screen hx, (masks_iff.mp (box_mem (rect_ends hx).2)).2.2]

theorem omitted_axes (hx : (screen n).Nonempty) :
    2 ^ (univ.filter (fun i => 2 ≤ n i)).card ≤ (screen n).card := by
  rw [screen_card,volume,← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_le_prod'
  intro i _
  have := (mem_screen.mp (rect_ends hx).2 i).1
  split
  · rename_i h
    exact Int.toNat_le_toNat h
  · exact Int.toNat_le_toNat this

/-- Each shift and each normalized prescribed offset plus one is a cell.
Consequently both types of indices fit in a screen address. -/
theorem addresses (hv : Valid (screen n) A B T) (hn : (axes ι).loc (A ∪ B) = 0) :
    T ⊆ screen n ∧ shift (A ∪ B) 1 ⊆ screen n := by
  have hd : A ∪ B ∈ shapes (axes ι) (screen n) :=
    mem_shapes.mpr ⟨hv.mask,hn,hv.active.mono hv.allowed⟩
  have h := shape_bounds hd
  have hf := hv.allowed
  rw [shape_fits hd] at hf
  constructor
  · intro v hv
    apply mem_screen.mpr
    intro i
    have hp := mem_screen.mp (hf hv) i
    have hs := mem_screen.mp h i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply] at hp
    omega
  · apply (fits_iff hv.mask).mp
    rw [shape_fits hd]
    apply mem_screen.mpr
    intro i
    have hs := mem_screen.mp h i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply]
    omega

end Grid.Recognition

