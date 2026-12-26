import Grid.UniformTransportClasses
import Grid.ComplexityCertificate

/-! Transporting a bounded rule dictionary preserves the rule budget
and the exact full/specified shift convention. -/
namespace Grid.UniformTransport.Embedding
open Finset
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
variable (e : Embedding G H)

theorem allowed_image (b : H) (X : Finset G) (full : Bool) (f : Finset (Finset H)) :
    Certificate.Allowed (e.push b X) full f ↔
      ∃ g, Certificate.Allowed X full g ∧ e.tables b g = f := by
  constructor
  · rintro ⟨P,Q,S,hV,hFull,rfl⟩
    obtain ⟨A,B,T,z,h,hA,hB,hT⟩ := e.descend b hV
    refine ⟨table X A B T,⟨A,B,T,h,?_,rfl⟩,?_⟩
    · intro yes
      have hh : shift S (-z) = fits (e.push b X) (shift P z ∪ shift Q z) := by
        rw [← shift_union,fits_shift hV.mask,hFull yes]
      rw [hT,hA,hB,← e.push_union,e.fits_push 0 b X _ h.mask,sub_zero] at hh
      exact (e.supports b).injective hh
    · have he := rebase_table (e.push b X) P Q S z
      rw [hA,hB,hT] at he
      have ht := e.table_push 0 b X A B T
      rw [sub_zero] at ht
      exact ht.symm.trans he
  · rintro ⟨_,⟨A,B,T,h,hFull,rfl⟩,rfl⟩
    refine ⟨e.push 0 A,e.push 0 B,e.push (b-0) T,e.valid_push.mpr h,?_,(e.table_push ..).symm⟩
    intro hy
    rw [hFull hy,← e.push_union,e.fits_push 0 b X _ h.mask]

theorem tables_big_union (b : H) (D : Finset (Finset (Finset G))) :
    e.tables b (D.biUnion id) = (e.families b D).biUnion id := by
  ext E
  rw [e.mem_tables,mem_biUnion]
  constructor
  · rintro ⟨U,hU,rfl⟩
    obtain ⟨f,hf,hU⟩ := mem_biUnion.mp hU
    exact ⟨e.tables b f,Finset.mem_map.mpr ⟨f,hf,rfl⟩,e.push_mem_tables.mpr hU⟩
  · rintro ⟨f,hf,hE⟩
    obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hf
    obtain ⟨U,hU,rfl⟩ := e.mem_tables.mp hE
    exact ⟨U,mem_biUnion.mpr ⟨g,hg,hU⟩,rfl⟩

private theorem families_surj_on (b : H) (D : Finset (Finset (Finset H)))
    (h : ∀ F ∈ D, ∃ f, e.tables b f = F) :
    ∃ C, e.families b C = D := by
  induction D using Finset.induction_on with
  | empty => exact ⟨∅,rfl⟩
  | @insert F D _ ih =>
    obtain ⟨f,hf⟩ := h F (mem_insert_self ..)
    obtain ⟨C,hC⟩ := ih (fun U hU => h U (mem_insert_of_mem hU))
    refine ⟨insert f C,?_⟩
    rw [families,Finset.map_insert,← families,hC]
    exact congrArg (fun g => insert g D) hf

theorem dictionary_budget (b : H) (X : Finset G) (full : Bool) (f : Finset (Finset G)) (k : ℕ) :
    Certificate.Dictionary (e.push b X) full (e.tables b f) k ↔
      Certificate.Dictionary X full f k := by
  constructor
  · rintro ⟨D,hD,hAllowed,hf⟩
    obtain ⟨C,rfl⟩ := e.families_surj_on b D (fun F hF => by
      obtain ⟨f,_,he⟩ := (e.allowed_image b X full F).mp (hAllowed F hF)
      exact ⟨f,he⟩)
    refine ⟨C,by simpa only [families,card_map] using hD,?_,?_⟩
    · intro F hF
      have h := hAllowed (e.tables b F) (Finset.mem_map.mpr ⟨F,hF,rfl⟩)
      obtain ⟨g,hg,he⟩ := (e.allowed_image b X full _).mp h
      exact Finset.map_injective _ he ▸ hg
    · rw [← e.tables_big_union] at hf
      exact Finset.map_injective _ hf
  · rintro ⟨D,hD,hAllowed,rfl⟩
    refine ⟨e.families b D,by simpa only [families,card_map] using hD,?_,
      (e.tables_big_union b D).symm⟩
    intro F hF
    obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hF
    exact (e.allowed_image b X full _).mpr ⟨g,hAllowed g hg,rfl⟩

end Grid.UniformTransport.Embedding
