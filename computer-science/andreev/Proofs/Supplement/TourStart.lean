import PairFrame

namespace Andreev.ShortTour

open Andreev.Direct Andreev.Cuts

theorem starts_iff {d M : ℕ} (fit : M < 2^d) (path : Fin M ↪ Position d)
    (root : Fin M) (x : Position d → ℕ) :
    Starts path root x ↔ ∃ v : Fin M → Fin M, begins root v ∧
      ∀ i : Position d, x i = inputPair path v i.val := by
  constructor
  · rintro ⟨onPath, offPath⟩
    let v : Fin M → Fin M := fun j =>
      ⟨x (path j) / 2^d - 1, by have := onPath j; omega⟩
    have key (j : Fin M) : (v j).val + 1 = x (path j) / 2^d := by
      change x (path j) / 2^d - 1 + 1 = _
      have := (onPath j).1
      omega
    refine ⟨v, ?_, ?_⟩
    · intro j first
      apply Fin.ext
      have rootKey := (onPath j).2.2.2 first
      have := key j
      omega
    · intro i
      by_cases h : ∃ j, path j = i
      · obtain ⟨j, rfl⟩ := h
        have quotient : inputPair path v (path j).val / 2^d = x (path j) / 2^d := by
          rw [inputKey fit, as_nat_at, city_at]
          exact key j
        have remainder : inputPair path v (path j).val % 2^d = x (path j) % 2^d := by
          rw [inputData fit, as_nat_at, city_at, (onPath j).2.2.1]
          exact key (finRotate M j)
        calc
          x (path j) = 2^d * (x (path j) / 2^d) + x (path j) % 2^d :=
            (Nat.div_add_mod _ _).symm
          _ = inputPair path v (path j).val := by
            rw [← quotient, ← remainder, Nat.div_add_mod]
      · rw [offPath i h, inputPair, as_nat_at, as_nat_at, city_off path v i h,
          city_off path (v ∘ finRotate M) i h]
        simp
  · rintro ⟨v, first, encoded⟩
    have key (j : Fin M) : x (path j) / 2^d = (v j).val + 1 := by
      rw [encoded, inputKey fit, as_nat_at, city_at]
      rfl
    refine ⟨?_, ?_⟩
    · intro j
      refine ⟨by rw [key]; omega, ?_, ?_, ?_⟩
      · rw [key]
        exact (v j).isLt
      · rw [key, encoded, inputData fit, as_nat_at, city_at]
        rfl
      · intro h
        rw [key, first j h]
    · intro i h
      rw [encoded, inputPair, as_nat_at, as_nat_at, city_off path v i h,
        city_off path (v ∘ finRotate M) i h]
      simp

#print axioms Andreev.ShortTour.starts_iff

end Andreev.ShortTour
