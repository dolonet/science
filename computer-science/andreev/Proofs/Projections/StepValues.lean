import LayerProgram

namespace Andreev.Direct

def stepValues {d : ℕ} {A : Type} [LinearOrder A] (hd : 0 < d) (t : ℕ)
    (x : Position d → A) (i : Position d) : A :=
  if levelAt d t < groupAt d t then
    let a := x (lowSite hd t i)
    let b := x (highSite hd t i)
    if i = lowSite hd t i then min a b else max a b
  else x i

theorem step_values {d : ℕ} {A : Type} [LinearOrder A] (hd : 0 < d) (t : ℕ)
    (x : Position d → A) (active : levelAt d t < groupAt d t) (i : Position d) :
    let u := lowSite hd t i
    let v := highSite hd t i
    stepValues hd t x u = min (x u) (x v) ∧ stepValues hd t x v = max (x u) (x v) := by
  obtain ⟨hne, _, hlu, hhu, hlv, hhv⟩ := clock_sites hd t i
  constructor
  · simp [stepValues, active, hlu, hhu]
  · simp [stepValues, active, hlv, hhv, Ne.symm hne]

private theorem fin_min_max {n : ℕ} (a b : Fin n) :
    (min a b).val = min a.val b.val ∧ (max a b).val = max a.val b.val := by
  rcases le_total a b with hab | hba
  · have hval : a.val ≤ b.val := hab
    simp [min_eq_left hab, min_eq_left hval, max_eq_right hab, max_eq_right hval]
  · have hval : b.val ≤ a.val := hba
    simp [min_eq_right hba, min_eq_right hval, max_eq_left hba, max_eq_left hval]

theorem step_values_nat {d M : ℕ} (hd : 0 < d) (t : ℕ) (x : Position d → Fin (M+1))
    (y : ℕ → ℕ) (h : ∀ i, (x i).val = y i.val) (i : Position d) :
    (stepValues hd t x i).val = clockStep d t y i.val := by
  by_cases active : levelAt d t < groupAt d t
  · obtain ⟨_, hi, _⟩ := clock_sites hd t i
    obtain ⟨hmin, hmax⟩ := step_values hd t x active i
    obtain ⟨cmin, cmax⟩ := clock_outputs hd t i y active
    obtain ⟨vmin, vmax⟩ := fin_min_max (x (lowSite hd t i)) (x (highSite hd t i))
    rcases hi with hi | hi
    · exact (congrArg (fun j => (stepValues hd t x j).val) hi).trans <| by
        rw [hmin, vmin, h, h, ← cmin, ← hi]
    · exact (congrArg (fun j => (stepValues hd t x j).val) hi).trans <| by
        rw [hmax, vmax, h, h, ← cmax, ← hi]
  · simpa only [stepValues, clockStep, if_neg active] using h i

#print axioms Andreev.Direct.step_values
#print axioms Andreev.Direct.step_values_nat

end Andreev.Direct
