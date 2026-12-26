import Grid.FiniteCollection
import Grid.FiniteSlice

/-! Numerical bounds backed by explicit lists. The range of a binary
number is only generated when a polynomial clock is available. -/
namespace Grid.FiniteProgram
open Realized
variable {α β γ : Type} [Data α] [Data β] [Data γ]

def Bounded (f : α → ℕ) := Realized (fun x => List.range (f x))

namespace Bounded
variable {f g : α → ℕ} {l : α → List β}

theorem range (h : Bounded f) : Realized (fun x => List.range (f x)) := h

theorem val (h : Bounded f) : Realized f := by
  apply h.range.len.congr
  intro x; exact List.length_range _

theorem comp {u : γ → α} (h : Bounded f) (hu : Realized u) :
    Bounded (fun x => f (u x)) := h.range.comp hu

theorem const (n : ℕ) : Bounded (fun _ : α => n) := Realized.const (List.range n)

theorem len (h : Realized l) : Bounded (fun x => (l x).length) := h.rangeLen

theorem add (h : Bounded f) (k : Bounded g) : Bounded (fun x => f x + g x) := by
  apply (h.range.append k.range).rangeLen.congr
  intro x; simp only [List.length_append,List.length_range]

theorem mul (h : Bounded f) (k : Bounded g) : Bounded (fun x => f x * g x) := by
  apply (h.range.product k.range).rangeLen.congr
  intro x; congr 1; exact (List.length_product (List.range (f x)) (List.range (g x))).trans
    (by rw [List.length_range,List.length_range])

theorem pow (h : Bounded f) (d : ℕ) : Bounded (fun x => (f x)^d) := by
  induction d with
  | zero => simp only [pow_zero]; exact const 1
  | succ d ih => simp only [pow_succ]; exact ih.mul h

theorem cap (h : Bounded f) (k : Realized g) : Bounded (fun x => min (g x) (f x)) := by
  apply (h.range.take k).rangeLen.congr
  intro x; simp only [List.length_take,List.length_range]

theorem of_le (h : Bounded f) (k : Realized g) (hle : ∀ x, g x ≤ f x) : Bounded g := by
  apply (h.cap k).range.congr
  intro x; rw [min_eq_left (hle x)]

end Bounded
end Grid.FiniteProgram
