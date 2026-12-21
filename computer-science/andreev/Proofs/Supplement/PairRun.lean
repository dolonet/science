import PairFrame

namespace Andreev.ShortTour

open Andreev.Direct Andreev.Cuts

variable {d n M : ℕ}

noncomputable def course (path : Fin M ↪ Position d) (v : Fin M → Fin M) :=
  sheetOf d (inputPair path v)

theorem course_lt (hd : 0 < d) (fit : M < 2^d) (path : Fin M ↪ Position d)
    (v : Fin M → Fin M) (t : TimeIndex d) (i : Position d) :
    course path v t i < 2^d * 2^d := by
  have bound (j : ℕ) (_ : j < 2^d) : inputPair path v j ≤ 2^d * 2^d - 1 := by
    let P := 2^d
    let u := asNat (cityWord path v) j
    let w := asNat (cityWord path (v ∘ finRotate M)) j
    have hu : u < P := asNat_small fit _ _
    have hw : w < P := asNat_small fit _ _
    have h : P*u+w < P*P := calc
      P*u+w < P*u+P := Nat.add_lt_add_left hw _
      _ = P*(u+1) := by rw [Nat.mul_succ]
      _ ≤ P*P := Nat.mul_le_mul_left P hu
    change P*u+w ≤ P*P-1
    omega
  have hp : 0 < 2^d * 2^d := by positivity
  have h := history_bound hd bound t.val i.val i.isLt
  change history d (inputPair path v) t.val i.val < 2^d * 2^d
  exact lt_of_le_of_lt h (Nat.sub_lt hp (Nat.zero_lt_succ _))

theorem ends_iff (hd : 0 < d) (fit : n+1 < 2^d) (path : Fin (n+1) ↪ Position d)
    (root : Fin (n+1)) (v : Fin (n+1) → Fin (n+1)) (z : Fin (n+1) → Fin (n+1) → Bool) :
    (begins root v ∧ Ends fit z (course path v (Fin.last (d^2)))) ↔
      ∃! t : Tours root, v = visitOrder t ∧ z = tourIncidence t := by
  rw [← exact_sorted_test fit path root v z]
  simp only [Ends,course,sheet_last hd]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact ⟨fun h i hi => h ⟨i,hi⟩, fun h i => h _ i.isLt⟩

#print axioms course_lt
#print axioms ends_iff

end Andreev.ShortTour
