import Grid.FixedCheckFields

/-! Mixed radix coordinates use one division per earlier dimension.
Equal differences are compared with two sums of nonnegative numbers. -/
namespace Grid.FixedCheck
open FiniteProgram BudgetVerify
open FiniteProgram.Realized
variable {α : Type} [Data α]

def axis (s : List ℕ) (u j : ℕ) :=
  ((s.take j).foldl (· / ·) u) % ((s.get? j).getD 1) + 1

def delta (z : Input) (p q : Pair) :=
  (List.range z.1.length).all (fun i =>
    decide (axis z.1 p.1 i + axis z.1 q.2 i = axis z.1 q.1 i + axis z.1 p.2 i))

theorem axis_code {s : α → List ℕ} {u j : α → ℕ}
    (hs : Realized s) (hu : Realized u) (hj : Realized j) :
    Realized (fun x => axis (s x) (u x) (j x)) := by
  let v (p : α × ℕ × ℕ) := p.2.2 / p.2.1
  have hv : Realized v := snd.right.div snd.left
  have hi : Increments v 0 0 := by
    intro x i w
    simp only [v,num_width,zero_mul,add_zero]
    exact Nat.size_le_size (Nat.div_le_self _ _)
  exact (((hs.take hj).fold hu hv hi).mod ((hs.get hj).orDefault (const 1))).add (const 1)

theorem delta_code {z : α → Input} {p q : α → Pair}
    (hz : Realized z) (hp : Realized p) (hq : Realized q) :
    Realized (fun x => delta (z x) (p x) (q x)) := by
  have aux {a : α → ℕ} (h : Realized a) :
      Realized (fun t : α × ℕ => axis (z t.1).1 (a t.1) t.2) :=
    axis_code (hz.left.comp fst) (h.comp fst) snd
  exact hz.left.rangeLen.all (((aux hp.left).add (aux hq.right)).eqNum
    ((aux hq.left).add (aux hp.right)))

open Verifier.Loop

theorem axis_value (s : List ℕ) (u : ℕ) (i : Fin s.length) :
    (axis s u i.val : ℤ) = coords (sideVector s) u i := by
  induction s generalizing u with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [axis,coords,sideVector]
    · have he : sideVector (a::t) ∘ Fin.succ = sideVector t := by funext x; rfl
      rw [coords,Fin.cases_succ,he]
      have h : (sideVector (a::t) (0 : Fin (t.length+1))).toNat = a := by simp [sideVector]
      rw [h,← ih]
      rfl

theorem all_fin (n : ℕ) (p : ℕ → Bool) :
    (List.range n).all p = true ↔ ∀ i : Fin n, p i.val = true := by
  simp only [List.all_eq_true,List.mem_range]
  exact ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩

theorem any_fin (n : ℕ) (p : ℕ → Bool) :
    (List.range n).any p = true ↔ ∃ i : Fin n, p i.val = true := by
  simp only [List.any_eq_true,List.mem_range]
  exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩⟩

end Grid.FixedCheck
