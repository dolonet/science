import Grid.FixedGreedyMasks

/-! Completeness of the mask enumeration. Fit sends the selected cell
into the grid on every allowed displacement, so its possible images
can be stored as an ordinary row mask. -/
namespace Grid.FixedGreedy
open BudgetVerify Verifier Verifier.Loop FixedCheck GreedyCover
variable (b : Box)
local notation "n₀" => volume b.h
local notation "Ω" => screen b.h
local notation "R" => layout b.sides_positive
local notation "Z" => FixedCheck.load b []

open Finset
local notation "pt" => point b

theorem seed_exists {full : Bool} (c : Certificate.Code (Fin b.sides.length → ℤ))
    (h : Certificate.Check Ω full c) :
    ∃ s ∈ seeds Z, interpret b (chooseSlots b s) = writeCode Ω c := by
  obtain ⟨A,B,T⟩ := c
  change A ∪ B ⊆ Ω ∧ T ⊆ _ ∧ T.card ≤ _ ∧ Valid Ω A B T ∧ _ at h
  obtain ⟨a,ha,pa⟩ := mask_exists b A (union_subset_iff.mp h.1).1
  obtain ⟨d,hd,pd⟩ := mask_exists b B (union_subset_iff.mp h.1).2
  obtain ⟨x,hx⟩ := h.2.2.2.1.mask
  obtain ⟨k,hk⟩ := (R).cell.surjective ⟨x,h.1 hx⟩
  have he : (pt) k = x := congrArg Subtype.val hk
  have hm (v) (hv : v ∈ T) : (pt) k + v ∈ Ω := by
    rw [he]; exact h.2.2.2.1.fits v hv (shifted hx v)
  obtain ⟨u,hu,pu⟩ := shifts_exist b k hm
  let s : Seed := ((a,d),(k.val,u))
  have hs : s ∈ seeds Z := by
    have hc : k.val ∈ FixedCheck.cells Z := by rw [raw_cells]; exact List.mem_range.mpr k.isLt
    exact List.mem_product.mpr ⟨List.mem_product.mpr ⟨ha,hd⟩,List.mem_product.mpr ⟨hc,hu⟩⟩
  refine ⟨s,hs,?_⟩
  funext j
  obtain ⟨j,rfl⟩ := (R).slot.surjective j
  rw [interpret,Function.comp_apply,Equiv.symm_apply_apply]
  apply Bool.eq_iff_iff.mpr
  rcases j with i|i|⟨i,j⟩
  · change a.testBit i.val = true ↔ decide ((pt) i ∈ A) = true
    rw [decide_eq_true_eq]; exact pa i
  · change d.testBit i.val = true ↔ decide ((pt) i ∈ B) = true
    rw [decide_eq_true_eq]; exact pd i
  · change placed Z s i.val j.val = true ↔ decide ((pt) i - (pt) j ∈ T) = true
    rw [decide_eq_true_eq]; exact pu a d i j

theorem covers_all (full : Bool) (S : Finset (Finset (Fin b.sides.length → ℤ)))
    (hs : S ∈ ruleTables Ω full) :
    ∃ s ∈ seeds Z, valid Z full (record Z s) = true ∧
      denotes (rowName b) (label Z (record Z s)) = S := by
  obtain ⟨c,hc,rfl⟩ := Certificate.encode (Certificate.allowed_iff.mpr hs)
  obtain ⟨s,h,he⟩ := seed_exists b c hc
  refine ⟨s,h,?_⟩
  rw [record_pack,valid_eq,label_exact,decode,he,read_write hc]
  exact ⟨⟨write_coherent hc,hc⟩,rfl⟩

end Grid.FixedGreedy
