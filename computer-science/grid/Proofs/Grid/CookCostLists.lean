import Grid.CookCostInput

/-! Composition rules for list-cell charges, with the size of the
materialized outer list available to its consumer. -/
namespace Grid.Complexity.CookTableau
namespace Scan

def append (left right : Scan (List α)) : Scan (List α) :=
  ⟨left.value ++ right.value, left.visits+right.visits+left.value.length+1⟩

@[simp] theorem append_value (left right : Scan (List α)) :
    (append left right).value = left.value ++ right.value := rfl

def total (step : Scan (List α)) : ℕ := step.visits+step.value.length

def eachCharge (n K : ℕ) : ℕ := n*(3*K+3)+2

def appendCharge (A B : ℕ) : ℕ := 2*(A+B)+1

theorem append_total {left right : Scan (List α)} {A B : ℕ}
    (hleft : left.total ≤ A) (hright : right.total ≤ B) :
    (append left right).total ≤ appendCharge A B := by
  dsimp only [total] at hleft hright
  simp only [append,total,appendCharge,List.length_append]
  omega

theorem each_total (n K : ℕ) (f : Fin n → Scan (List α))
    (h : ∀ i, (f i).total ≤ K) :
    (each n f).total ≤ eachCharge n K := by
  have hn := each_visits n f K K (fun i => by have hi := h i; unfold total at hi; omega)
  have hl : (each n f).value.length ≤ n*K := by
    rw [each_value]
    calc
      _ ≤ (List.finRange n).length*K := bind_length_le _ fun i _ =>
        Nat.le_trans (Nat.le_add_left _ _) (h i)
      _ = n*K := by simp
  unfold total eachCharge
  have he : 3*K+3 = (K+K+3)+K := by omega
  rw [he,Nat.mul_add]
  omega

theorem visits_le_total (s : Scan (List α)) : s.visits ≤ s.total :=
  Nat.le_add_right _ _

end Scan
end Grid.Complexity.CookTableau
