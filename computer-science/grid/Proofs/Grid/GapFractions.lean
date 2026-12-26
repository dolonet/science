import Grid.GapNoAdjacent

/-! Exact fractions in the two-start comparison, with the denominator
taken before testing either form of invariance. -/
namespace Grid.White.Examples
open Finset
open SharpLine (anchor)

theorem sample_counts (X : Finset ℤ) :
    let S := selected X two
    S.card = ∑ T ∈ pairs X, (3^(fits X T).card - 1) ∧
      (stablePart X S).card = (S ∩ good X).card + ∑ T ∈ pairs X, (gap X T).card := by
  intro S
  have sub : pairs X ⊆ shapes anchor X := filter_subset _ _
  have small (T : Finset ℤ) : gap X T ⊆ byStart X T := by classical exact filter_subset _ _
  have dis : ∀ T ∈ pairs X, ∀ U ∈ pairs X, T ≠ U → Disjoint (byStart X T) (byStart X U) :=
    fun _ ht _ hu => start_disjoint (sub ht) (sub hu)
  have he : S = (pairs X).biUnion (byStart X) := selected_union anchor X two
  constructor
  · rw [he,card_biUnion dis]
    exact sum_congr rfl fun _ ht => card_byStart (sub ht)
  · have hh : ∀ T ∈ pairs X, ∀ U ∈ pairs X, T ≠ U → Disjoint (gap X T) (gap X U) :=
      fun T ht U hu hn => Disjoint.mono (small T) (small U) (dis T ht U hu hn)
    rw [← card_biUnion hh]
    exact partition_count anchor X two

theorem single_gap {X T : Finset ℤ} (h : T ∈ pairs X) (k : (fits X T).card = 1) :
    (gap X T).card = 1 := by
  have ht := (mem_filter.mp h).1
  have he := (half ht).2.mpr k
  rw [card_byStart ht,k] at he
  omega

def Fraction (X : Finset ℤ) (g n : ℕ) :=
  let S := selected X two
  S.card = n ∧ (stablePart X S).card = (S ∩ good X).card + g ∧
    ((stablePart X S).card:ℚ) / S.card - ((S ∩ good X).card:ℚ) / S.card = (g:ℚ)/n

theorem fraction {X : Finset ℤ} {g n : ℕ}
    (hd : ∑ T ∈ pairs X, (3^(fits X T).card - 1) = n)
    (hg : ∑ T ∈ pairs X, (gap X T).card = g) : Fraction X g n := by
  obtain ⟨h₁,h₂⟩ := sample_counts X
  rw [hd] at h₁
  rw [hg] at h₂
  exact ⟨h₁,h₂,by rw [h₂,h₁,Nat.cast_add,add_div,add_sub_cancel_left]⟩

theorem consecutive : Fraction row 1 10 := by
  have ha : a ∈ pairs row := by rw [groups.1]; decide
  have hb : b ∈ pairs row := by rw [groups.1]; decide
  have ne : a ∉ ({b} : Finset (Finset ℤ)) := by decide
  apply fraction
  · rw [groups.1,sum_insert ne,sum_singleton,counts.1,counts.2.1]
    decide
  · rw [groups.1,sum_insert ne,sum_singleton,no_adjacent (mem_filter.mp ha).1,
      single_gap hb counts.2.1]

theorem separated : Fraction sparse 3 6 := by
  have ha : a ∈ pairs sparse := by rw [groups.2]; decide
  have hb : b ∈ pairs sparse := by rw [groups.2]; decide
  have hc : c ∈ pairs sparse := by rw [groups.2]; decide
  have ne : a ∉ ({b,c} : Finset (Finset ℤ)) := by decide
  have ne' : b ∉ ({c} : Finset (Finset ℤ)) := by decide
  obtain ⟨_,_,fa,fb,fc⟩ := counts
  apply fraction
  · rw [groups.2,sum_insert ne,sum_insert ne',sum_singleton,fa,fb,fc]
    decide
  · rw [groups.2,sum_insert ne,sum_insert ne',sum_singleton,
      single_gap ha fa,single_gap hb fb,single_gap hc fc]
    decide

end Grid.White.Examples
