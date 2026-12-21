import WordBag
import BitonicStep
import SortedHalves

namespace Andreev.Direct

theorem bitonic_halves {n : ℕ} (hn : 0 < n) {x : ℕ → ℕ}
    (up : InOrder n false x) (down : InOrder n true (back n x)) : Bitonic (2*n) x := by
  intro t
  apply sorted_halves hn
  · intro i j ij hj h
    exact h.trans (by simpa using up i j ij hj)
  · intro i j hi ij hj h
    have le := down (i-n) (j-n) (by omega) (by omega)
    simp only [back, Nat.sub_add_cancel hi, Nat.sub_add_cancel (hi.trans ij),
      if_true] at le
    exact h.trans le

theorem bitonic_children {n : ℕ} (hn : 0 < n) {x : ℕ → ℕ}
    (h : Bitonic (2*n) x) (desc : Bool) :
    Bitonic n (earlier desc n x) ∧ Bitonic n (later desc n x) ∧
    ∀ i j, i < n → j < n →
      if desc then later desc n x j ≤ earlier desc n x i
      else earlier desc n x i ≤ later desc n x j := by
  obtain ⟨lo,hi,le⟩ := bitonic_step hn h
  cases desc
  · exact ⟨lo,hi,le⟩
  · exact ⟨hi,lo,fun i j a b => le j i b a⟩

theorem join_order {n : ℕ} {x : ℕ → ℕ} {desc : Bool}
    (front : InOrder n desc x) (last : InOrder n desc (back n x))
    (cross : ∀ i j, i < n → j < n →
      if desc then back n x j ≤ x i else x i ≤ back n x j) :
    InOrder (2*n) desc x := by
  intro i j ij hj
  by_cases low : j < n
  · exact front i j ij low
  have high : n ≤ j := by omega
  by_cases small : i < n
  · simpa only [back, Nat.sub_add_cancel high] using cross i (j-n) small (by omega)
  · have big : n ≤ i := by omega
    simpa only [back, Nat.sub_add_cancel high, Nat.sub_add_cancel big] using
      last (i-n) (j-n) (by omega) (by omega)

#print axioms bitonic_halves
#print axioms bitonic_children
#print axioms join_order

end Andreev.Direct
