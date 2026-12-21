import CircularRun

namespace Andreev.Direct

/-- All superlevel sets are circular intervals on the first n positions. -/
def Bitonic (n : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ t, Circular n (fun i => t ≤ x i)

def InOrder (n : ℕ) (desc : Bool) (x : ℕ → ℕ) : Prop :=
  ∀ i j, i ≤ j → j < n → if desc then x j ≤ x i else x i ≤ x j

def lows (n : ℕ) (x : ℕ → ℕ) (i : ℕ) := min (x i) (x (i+n))

def highs (n : ℕ) (x : ℕ → ℕ) (i : ℕ) := max (x i) (x (i+n))

theorem bitonic_congr {n : ℕ} {x y : ℕ → ℕ} (same : ∀ i, i < n → x i = y i)
    (h : Bitonic n x) : Bitonic n y := by
  intro t
  obtain ⟨a,b,ha,hab,hb,hit⟩ := h t
  exact ⟨a,b,ha,hab,hb,fun i hi => by simpa only [same i hi] using hit i hi⟩

theorem inOrder_congr {n : ℕ} {desc : Bool} {x y : ℕ → ℕ}
    (same : ∀ i, i < n → x i = y i) (h : InOrder n desc x) : InOrder n desc y := by
  intro i j le hj
  rw [← same i (le.trans_lt hj),← same j hj]
  exact h i j le hj

#print axioms bitonic_congr
#print axioms inOrder_congr

end Andreev.Direct
