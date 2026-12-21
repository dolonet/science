import Numbering
import MembershipField

namespace Andreev.Signs

open Andreev.Bit Finset

variable {K : Type} [Field K]

noncomputable def prefixRows (z : Numbering K) (M : ℕ) : Finset K :=
  (univ.filter fun i : Fin z.size => i.val < M).map z.elem.toEmbedding

noncomputable def differences (S : Finset K) : Finset K := by
  classical
  exact (S ×ˢ S).image fun t => t.1 - t.2

theorem mem_prefix (z : Numbering K) (M : ℕ) (x : K) :
    x ∈ prefixRows z M ↔ (z.rank x).val < M := by
  rw [prefixRows, mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa [Numbering.rank] using (mem_filter.mp hi).2
  · intro hx
    exact ⟨z.rank x, mem_filter.mpr ⟨mem_univ _, hx⟩, z.elem.apply_symm_apply x⟩

theorem prefix_card (z : Numbering K) {M : ℕ} (hm : M ≤ z.size) :
    (prefixRows z M).card = M := by
  rw [prefixRows, card_map]
  conv_rhs => rw [← Fintype.card_fin M, ← card_univ]
  refine card_bij (fun i hi => (⟨i.val, (mem_filter.mp hi).2⟩ : Fin M)) ?_ ?_ ?_
  · exact fun _ _ => mem_univ _
  · intro i _ j _ e
    exact Fin.ext (congrArg (fun r : Fin M => r.val) e)
  · intro i _
    exact ⟨⟨i.val, i.isLt.trans_le hm⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, rfl⟩

theorem mem_differences (S : Finset K) (x : K) :
    x ∈ differences S ↔ ∃ a ∈ S, ∃ b ∈ S, a - b = x := by
  classical
  rw [differences, mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,h,e⟩
    exact ⟨a,(mem_product.mp h).1,b,(mem_product.mp h).2,e⟩
  · rintro ⟨a,ha,b,hb,e⟩
    exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,e⟩

theorem differences_card (S : Finset K) : S.card ≤ (differences S).card := by
  by_cases he : S.Nonempty
  · obtain ⟨b,hb⟩ := he
    let e : K ↪ K := ⟨fun a => a-b, fun _ _ h => sub_left_inj.mp h⟩
    have sub : S.map e ⊆ differences S := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      exact (mem_differences S _).mpr ⟨a,ha,b,hb,rfl⟩
    simpa only [card_map] using card_le_card sub
  · simp [not_nonempty_iff_eq_empty.mp he]

#print axioms mem_prefix
#print axioms prefix_card
#print axioms mem_differences
#print axioms differences_card

end Andreev.Signs
