import DicksonFiber
import DicksonGamma

namespace Andreev.Dickson

variable {E K : Type} [Field E] [Fintype E] [Field K] [Fintype K]

noncomputable def part (q : ℕ) (tw : Bool) (χ : Eˣ →* Multiplicative (ZMod 3))
    (b : Bool) : Finset Eˣ :=
  if b then (group E q tw).filter (fun u => χ u ≠ 1)
  else (group E q tw).filter (fun u => χ u = 1)

noncomputable def over (e : K →+* E) (tw : Bool) (χ : Eˣ →* Multiplicative (ZMod 3))
    (b : Bool) (z : K) : Finset Eˣ := by
  classical
  exact (part (Fintype.card K) tw χ b).filter (fun u => J u = e z)

noncomputable def rows (e : K →+* E) (tw : Bool) (χ : Eˣ →* Multiplicative (ZMod 3))
    (b : Bool) : Finset K := by
  classical
  exact Finset.univ.filter (fun z => (over e tw χ b z).Nonempty)

noncomputable def mark {α : Type} (s : Finset α) (x : α) : ℕ := by
  classical
  exact if x ∈ s then 1 else 0

noncomputable def ends (K : Type) [Field K] : Finset K := by
  classical
  exact {2,-2}

variable {q : ℕ} {e : K →+* E} {tw b : Bool} {χ : Eˣ →* Multiplicative (ZMod 3)}
    {u : Eˣ} {z : K}

theorem mem_part : u ∈ part q tw χ b ↔ Act q tw u ∧ (χ u = 1 ↔ b = false) := by
  cases b <;> simp [part,mem_group]

theorem mem_over : u ∈ over e tw χ b z ↔ u ∈ part (Fintype.card K) tw χ b ∧ J u = e z := by
  classical
  simp [over]

theorem mem_rows : z ∈ rows e tw χ b ↔
    ∃ u : Eˣ, Act (Fintype.card K) tw u ∧ (χ u = 1 ↔ b = false) ∧ J u = e z := by
  classical
  simp [rows,Finset.Nonempty,mem_over,mem_part,and_assoc]

theorem mem_ends : z ∈ ends K ↔ Special z := by
  classical
  simp [ends,Special]

theorem mark_in {α : Type} {s : Finset α} {x : α} (h : x ∈ s) : mark s x = 1 := by
  classical
  simp [mark,h]

theorem mark_out {α : Type} {s : Finset α} {x : α} (h : x ∉ s) : mark s x = 0 := by
  classical
  simp [mark,h]

theorem mark_sum {α : Type} [Fintype α] (s : Finset α) : ∑ x, mark s x = s.card := by
  classical
  simp [mark,Finset.sum_boole]

#print axioms mem_part
#print axioms mem_rows
#print axioms mem_over
#print axioms mem_ends
#print axioms mark_in
#print axioms mark_out
#print axioms mark_sum

end Andreev.Dickson
