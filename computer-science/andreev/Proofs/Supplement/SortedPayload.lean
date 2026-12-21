import SortedKeys

namespace Andreev.ShortTour

open Andreev.Direct Andreev.Cuts
open scoped BigOperators

variable {d M : ℕ}

theorem payload_check (fit : M < 2^d) (path : Fin M ↪ Position d)
    (v : Fin M → Fin M)
    (keys : ∀ i, i < 2^d → sortLayers d (inputPair path v) i / 2^d = cityTarget d M i)
    (j : Fin M) :
    sortLayers d (inputPair path v) (2^d - M + (v j).val) % 2^d =
      (v (finRotate M j)).val + 1 := by
  obtain ⟨i, hi, he⟩ := bag_find (batcher_sort d (inputPair path v)).1.symm (path j).isLt
  have keyAt := keys i hi
  rw [he, inputKey fit, as_nat_at, city_at] at keyAt
  have loc : i = 2^d - M + (v j).val := by
    unfold cityTarget at keyAt
    change (v j).val + 1 = i + 1 - (2^d - M) at keyAt
    omega
  rw [← loc, he, inputData fit, as_nat_at, city_at]
  rfl

theorem visit_rotate {n : ℕ} {root : Fin (n+1)} (t : Tours root) (i : Fin (n+1)) :
    t.val (visitOrder t i) = visitOrder t (finRotate (n+1) i) := by
  by_cases hs : i.val < n
  · have rotate : (finRotate (n+1) i).val = i.val + 1 :=
      congrArg Fin.val (finRotate_of_lt hs)
    exact visit_next t i _ rotate
  · have hi : i = Fin.last n := Fin.ext (show i.val = n by omega)
    rw [hi, finRotate_last]
    exact (visit_last t (Fin.last n) (by simp)).trans (visit_begins t 0 rfl).symm

noncomputable def sortedDestination (path : Fin M ↪ Position d)
    (v : Fin M → Fin M) (u : Fin M) : ℕ :=
  sortLayers d (inputPair path v) (2^d - M + u.val) % 2^d

theorem sorted_destination (fit : n+1 < 2^d) (path : Fin (n+1) ↪ Position d)
    {root : Fin (n+1)} (t : Tours root) (u : Fin (n+1)) :
    sortedDestination path (visitOrder t) u = (t.val u).val + 1 := by
  let j := (visitOrder t).symm u
  have hj : visitOrder t j = u := (visitOrder t).apply_symm_apply u
  have keys := (key_check_iff fit path (visitOrder t)).mpr (visitOrder t).bijective
  have payload := payload_check fit path (visitOrder t) keys j
  rw [← visit_rotate, hj] at payload
  exact payload

def tourIncidence {M : ℕ} {root : Fin M} (t : Tours root) (u w : Fin M) : Bool :=
  decide (t.val u = w)

theorem exact_sorted_test (fit : n+1 < 2^d) (path : Fin (n+1) ↪ Position d)
    (root : Fin (n+1)) (v : Fin (n+1) → Fin (n+1)) (z : Fin (n+1) → Fin (n+1) → Bool) :
    (begins root v ∧
      (∀ i, i < 2^d → sortLayers d (inputPair path v) i / 2^d = cityTarget d (n+1) i) ∧
      ∀ u w, z u w = decide (sortedDestination path v u = w.val + 1)) ↔
    ∃! t : Tours root, v = visitOrder t ∧ z = tourIncidence t := by
  have row_eq (t : Tours root) (u w : Fin (n+1)) :
      decide (sortedDestination path (visitOrder t) u = w.val + 1) = tourIncidence t u w := by
    rw [sorted_destination fit]
    simp [tourIncidence, Fin.ext_iff]
  constructor
  · rintro ⟨first, keys, row⟩
    obtain ⟨t, ht, unique⟩ := (visit_recovery root v).mp
      ⟨first, (key_check_iff fit path v).mp keys⟩
    refine ⟨t, ⟨ht, ?_⟩, fun t' ht' => unique t' ht'.1⟩
    funext u w
    rw [row u w, ht, row_eq]
  · rintro ⟨t, ⟨rfl, rfl⟩, _⟩
    exact ⟨visit_begins t, (key_check_iff fit path _).mpr (visitOrder t).bijective,
      fun u w => (row_eq t u w).symm⟩

#print axioms payload_check
#print axioms visit_rotate
#print axioms sorted_destination
#print axioms exact_sorted_test

end Andreev.ShortTour
