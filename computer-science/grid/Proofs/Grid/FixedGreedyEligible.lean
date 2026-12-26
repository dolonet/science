import Grid.FixedGreedyExhaustive

/-! The generated lists can contain duplicates. Their images as sets
are precisely the two mathematical candidate families. -/
namespace Grid.FixedGreedy
open BudgetVerify Verifier Verifier.Loop FixedCheck GreedyCover
variable (b : Box)
local notation "n₀" => volume b.h
local notation "Ω" => screen b.h
local notation "R" => layout b.sides_positive
local notation "Z" => FixedCheck.load b []

open Finset
variable {full : Bool}

theorem mem_catalogue (t : Tag) : t ∈ catalogue Z full ↔
    (∃ s ∈ seeds Z, valid Z full (record Z s) = true ∧ label Z (record Z s) = t) ∧
      permitted Z t = true := by
  simp only [catalogue,List.mem_filter,List.mem_map]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨w,⟨⟨s,hs,rfl⟩,hm⟩,he⟩
    exact ⟨s,hs,hm,he⟩
  · rintro ⟨s,hs,hm,he⟩
    exact ⟨_,⟨⟨s,hs,rfl⟩,hm⟩,he⟩

theorem catalogue_fits : Fits (catalogue Z full) (2^volume b.h) := by
  intro t ht
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := (mem_catalogue b _).mp ht
  exact inside_filter (input_inside b) _

theorem catalogue_record {t : Tag} (h : t ∈ catalogue Z full) :
    ∃ w : Slot (volume b.h) → Bool, t.1 = pack w ∧
      Coherent (interpret b w) ∧ Certificate.Check Ω full (readCode (interpret b w)) ∧
      denotes (rowName b) t = decode b w := by
  obtain ⟨⟨s,_,hv,rfl⟩,_⟩ := (mem_catalogue b _).mp h
  rw [record_pack,valid_eq] at hv
  rw [record_pack]
  exact ⟨_,rfl,hv.1,hv.2,label_exact b (chooseSlots b s)⟩

theorem eligible (S : Finset (Finset (Fin b.sides.length → ℤ))) :
    S ∈ (catalogue Z full).map (denotes (rowName b)) ↔ S ∈ eligibleTables Ω full b.target := by
  rw [eligibleTables,mem_filter,List.mem_map]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨w,_,_,hv,he⟩ := catalogue_record b ht
    have hp := (mem_catalogue b _).mp ht
    refine ⟨?_,(permitted_iff b t (catalogue_fits b t ht)).mp hp.2⟩
    rw [he]
    exact Certificate.allowed_iff.mp (Certificate.decode_allowed hv)
  · rintro ⟨hs,hu⟩
    obtain ⟨s,h,hv,he⟩ := covers_all b full S hs
    refine ⟨_,(mem_catalogue b _).mpr ⟨⟨s,h,hv,rfl⟩,?_⟩,he⟩
    apply (permitted_iff b (label Z (record Z s)) (inside_filter (input_inside b) _)).mpr
    rwa [he]

end Grid.FixedGreedy
