import CityBag
import VisitRecovery
import VisitArc

namespace Andreev.ShortTour

open Andreev.Direct Andreev.Cuts
open scoped BigOperators

theorem bag_map {n : ℕ} {a b : ℕ → ℕ} (h : SameBag n a b) (f : ℕ → ℕ) :
    SameBag n (f ∘ a) (f ∘ b) := fun g => h (g ∘ f)

theorem bag_find {n : ℕ} {a b : ℕ → ℕ} (h : SameBag n a b)
    {i : ℕ} (hi : i < n) : ∃ j, j < n ∧ b j = a i := by
  by_contra hn
  let f := fun x => if x = a i then 1 else 0
  have zero : (∑ j ∈ Finset.range n, f (b j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have ne : b j ≠ a i := fun e => hn ⟨j, Finset.mem_range.mp hj, e⟩
    simp [f, ne]
  have one : 1 ≤ ∑ j ∈ Finset.range n, f (a j) := by
    have h := Finset.single_le_sum (f := fun j => f (a j))
      (fun j (_ : j ∈ Finset.range n) => Nat.zero_le _) (Finset.mem_range.mpr hi)
    simpa [f] using h
  rw [h f, zero] at one
  omega

variable {d M : ℕ}

noncomputable def inputPair (path : Fin M ↪ Position d) (v : Fin M → Fin M) (i : ℕ) :=
  2^d * asNat (cityWord path v) i + asNat (cityWord path (v ∘ finRotate M)) i

theorem asNat_small (fit : M < 2^d) (w : Position d → Fin (M+1)) (i : ℕ) :
    asNat w i < 2^d := by
  unfold asNat
  split
  · exact (w _).isLt.trans_le (Nat.succ_le_of_lt fit)
  · positivity

theorem inputKey (fit : M < 2^d) (path : Fin M ↪ Position d)
    (v : Fin M → Fin M) (i : ℕ) : inputPair path v i / 2^d = asNat (cityWord path v) i := by
  simp [inputPair, Nat.mul_add_div (show 0 < (2:ℕ)^d by positivity),
    Nat.div_eq_of_lt (asNat_small fit _ _)]

theorem inputData (fit : M < 2^d) (path : Fin M ↪ Position d)
    (v : Fin M → Fin M) (i : ℕ) :
    inputPair path v i % 2^d = asNat (cityWord path (v ∘ finRotate M)) i := by
  simp [inputPair, Nat.mul_add_mod, Nat.mod_eq_of_lt (asNat_small fit _ _)]

theorem key_check_iff (fit : M < 2^d) (path : Fin M ↪ Position d) (v : Fin M → Fin M) :
    (∀ i, i < 2^d → sortLayers d (inputPair path v) i / 2^d = cityTarget d M i) ↔
      Function.Bijective v := by
  let output : ℕ → ℕ := fun i => sortLayers d (inputPair path v) i / 2^d
  have sorted : InOrder (2^d) false output := by
    intro i j hij hj
    exact Nat.div_le_div_right ((batcher_sort d (inputPair path v)).2 i j hij hj)
  have bag : SameBag (2^d) output (asNat (cityWord path v)) := by
    simpa only [Function.comp_def, inputKey fit] using
      bag_map (batcher_sort d (inputPair path v)).1 (fun x => x / 2^d)
  rw [← city_bag fit.le path]
  constructor
  · intro h
    exact bag.symm.trans (sameBag_of_agree h)
  · intro h
    exact sorted_unique (bag.trans h) sorted (city_sorted d M)

#print axioms bag_map
#print axioms bag_find
#print axioms asNat_small
#print axioms inputKey
#print axioms inputData
#print axioms key_check_iff

end Andreev.ShortTour
