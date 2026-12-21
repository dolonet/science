import ShortRead
import PairFrame

namespace Andreev.ShortTour

open Andreev.Direct Andreev.VNP

variable {d B : ℕ}

abbrev Slot (d : ℕ) := TimeIndex d × Position d × Bool × Fin 4

def unpack (w : Slot d → Fin B) : Sheet d := fun t i =>
  2^d * value 4 (fun j => w (t, i, true, j)) + value 4 (fun j => w (t, i, false, j))

private theorem unpack_div (base : B^4 = 2^d) (w : Slot d → Fin B)
    (t : TimeIndex d) (i : Position d) :
    unpack w t i / 2^d = value 4 (fun j => w (t, i, true, j)) := by
  have low : value 4 (fun j => w (t, i, false, j)) < 2^d := base ▸ value_lt _
  rw [unpack, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt low, Nat.add_zero]

private theorem unpack_mod (base : B^4 = 2^d) (w : Slot d → Fin B)
    (t : TimeIndex d) (i : Position d) :
    unpack w t i % 2^d = value 4 (fun j => w (t, i, false, j)) := by
  have low : value 4 (fun j => w (t, i, false, j)) < 2^d := base ▸ value_lt _
  rw [unpack, Nat.mul_add_mod, Nat.mod_eq_of_lt low]

theorem unpack_injective (base : B^4 = 2^d) :
    Function.Injective (unpack (d := d) (B := B)) := by
  intro v w eq
  funext slot
  obtain ⟨t, i, b, j⟩ := slot
  have cell := congrFun (congrFun eq t) i
  cases b
  · have low : unpack v t i % 2^d = unpack w t i % 2^d := congrArg (· % 2^d) cell
    rw [unpack_mod base, unpack_mod base] at low
    exact congrFun (value_injective B 4 low) j
  · have high : unpack v t i / 2^d = unpack w t i / 2^d := congrArg (· / 2^d) cell
    rw [unpack_div base, unpack_div base] at high
    exact congrFun (value_injective B 4 high) j

theorem unpack_full (base : B^4 = 2^d) (x : Sheet d)
    (small : ∀ t i, x t i < 2^d * 2^d) : ∃ w : Slot d → Fin B, unpack w = x := by
  have high (t : TimeIndex d) (i : Position d) :
      ∃ a : Fin 4 → Fin B, value 4 a = x t i / 2^d := by
    apply value_exists
    rw [base]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (small t i)
  have low (t : TimeIndex d) (i : Position d) :
      ∃ a : Fin 4 → Fin B, value 4 a = x t i % 2^d := by
    apply value_exists
    rw [base]
    exact Nat.mod_lt _ (by positivity)
  choose h hh using high
  choose l hl using low
  refine ⟨fun (t, i, b, j) => if b then h t i j else l t i j, ?_⟩
  funext t i
  simpa only [unpack, if_true, Bool.false_eq_true, if_false, hh, hl, Nat.add_comm]
    using Nat.mod_add_div (x t i) (2^d)

theorem unpack_scan {X I : Type} {u : X → I → Bool} (base : B^4 = 2^d)
    (w : X → Slot d → Fin B) (read : ∀ j, Reads u 1 (fun x => w x j))
    (t : TimeIndex d) (i : Position d) :
    PairScan u B (2^d) (fun x => unpack (w x) t i) := by
  exact ⟨⟨fun x j => w x (t, i, true, j), fun j => read _, fun x => (unpack_div base _ _ _).symm⟩,
    ⟨fun x j => w x (t, i, false, j), fun j => read _, fun x => (unpack_mod base _ _ _).symm⟩⟩

#print axioms Andreev.ShortTour.unpack_injective
#print axioms Andreev.ShortTour.unpack_full
#print axioms Andreev.ShortTour.unpack_scan

end Andreev.ShortTour
