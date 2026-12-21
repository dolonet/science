import PairFrame

namespace Andreev.ShortTour

open Andreev.Direct Andreev.Cuts

private theorem step_eq_clock {d : ℕ} (hd : 0 < d) (t : ℕ)
    (f : ℕ → ℕ) (i : Position d) :
    stepValues hd t (fun j => f j.val) i = clockStep d t f i.val := by
  by_cases active : levelAt d t < groupAt d t
  · obtain ⟨_, hi, _⟩ := clock_sites hd t i
    obtain ⟨hmin, hmax⟩ := step_values hd t (fun j => f j.val) active i
    obtain ⟨cmin, cmax⟩ := clock_outputs hd t i f active
    rcases hi with hi | hi
    · rw [hi]
      exact hmin.trans cmin.symm
    · rw [hi]
      exact hmax.trans cmax.symm
  · simp only [stepValues, clockStep, if_neg active]

private theorem sheet_steps {d : ℕ} (hd : 0 < d) (f : ℕ → ℕ) :
    Steps hd (sheetOf d f) := by
  intro t i
  change clockStep d t.val (history d f t.val) i.val =
    stepValues hd t.val (fun j => history d f t.val j.val) i
  exact (step_eq_clock hd t.val (history d f t.val) i).symm

theorem steps_iff {d : ℕ} (hd : 0 < d) (f : ℕ → ℕ) (x : Sheet d)
    (start : ∀ i : Position d, x 0 i = f i.val) : Steps hd x ↔ x = sheetOf d f := by
  constructor
  · intro hx
    funext t
    induction t using Fin.induction with
    | zero =>
      funext i
      exact start i
    | succ t ih =>
      funext i
      rw [hx t i, ih, sheet_steps hd f t i]
  · rintro rfl
    exact sheet_steps hd f

#print axioms Andreev.ShortTour.steps_iff

end Andreev.ShortTour
