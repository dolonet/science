import Grid.GuardRunPolicy

/-! Uniform polynomial reserve for the executed loop and port meter.
Each row-policy computation has its own separately stated bound. -/
namespace Grid.GuardRun
open Grid.Complexity.CookTableau (Scan)
open Grid.BudgetRun Grid.RectReader
open Grid.Physical.Static (Limit)

theorem coordinate_polynomial : HasBound (fun M _ => coordinateCap M) :=
  bound_add (bound_mul (bound_const 3) bound_first) (bound_const 4)

theorem geometry_polynomial : HasBound (fun M _ => geometryCap M) := by
  have p := bound_add (bound_mul bound_first
    (bound_add (bound_mul bound_first (bound_add coordinate_polynomial (bound_const 2)))
      (bound_const 2))) (bound_const 1)
  have q := bound_add (bound_mul (bound_const 2) coordinate_polynomial) (bound_const 2)
  have q := bound_add (bound_mul bound_first
    (bound_add (bound_mul bound_first (bound_add (bound_mul bound_first q) (bound_const 3)))
      (bound_const 2))) (bound_const 1)
  have r := bound_add (bound_mul bound_first (bound_add coordinate_polynomial (bound_const 1))) (bound_const 1)
  have r := bound_add (bound_mul bound_first (bound_add r (bound_const 2))) (bound_const 1)
  exact bound_add (bound_add (bound_add p q) r) (bound_const 2)

theorem rows_polynomial {cap : ℕ → ℕ} (h : HasBound (fun M _ => cap M)) :
    HasBound (fun M _ => rowsCap cap M) := by
  have linear := bound_mul (bound_const 2) bound_first
  have side := bound_add (bound_add (bound_mul bound_first (bound_add linear (bound_const 3))) linear) (bound_const 7)
  have row := bound_add (bound_add (bound_mul (bound_const 2) side) h) (bound_const 5)
  exact bound_add (bound_mul bound_first (bound_add row (bound_const 1))) (bound_const 1)

theorem read_polynomial {cap : ℕ → ℕ} (h : HasBound (fun M _ => cap M)) :
    HasBound (fun M _ => readCap cap M+1) := by
  have header := bound_add (bound_mul (bound_const 5) (bound_add bound_first (bound_const 2))) (bound_const 1)
  have body := bound_add (bound_add (rows_polynomial h)
    (bound_add geometry_polynomial (bound_const 1))) (bound_const 1)
  have body := bound_add (bound_add (bound_add bound_first (bound_const 1)) body) (bound_const 1)
  have verify := bound_add (bound_add (bound_add bound_first (bound_const 8)) body) (bound_const 1)
  exact bound_add (bound_add (bound_add header verify) (bound_const 1)) (bound_const 1)

theorem with_polynomial {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow)
    (h : HasBound (fun M _ => c.cap M)) :
    ∃ K d : ℕ, ∀ bits : List Bool,
      (runWith c bits).value = valid allow bits ∧ (runWith c bits).visits ≤ K*(bits.length+1)^d := by
  obtain ⟨K,d,h⟩ := read_polynomial h
  exact ⟨K,d,fun bits => ⟨runWith_value c bits,(runWith_visits c bits).trans (h bits.length 0)⟩⟩

def run (limit : Limit) (bits : List Bool) : Scan Bool := runWith (fixedPolicy limit) bits

@[simp] theorem run_value (limit : Limit) (bits : List Bool) : (run limit bits).value = valid limit.policy bits :=
  runWith_value _ _

theorem run_visits (limit : Limit) (bits : List Bool) :
    (run limit bits).visits ≤ readCap (policyCap limit) bits.length+1 := runWith_visits _ _

theorem execution (limit : Limit) :
    ∃ K d : ℕ, ∀ bits : List Bool,
      (run limit bits).value = valid limit.policy bits ∧ (run limit bits).visits ≤ K*(bits.length+1)^d :=
  with_polynomial (fixedPolicy limit) (policy_polynomial limit)

end Grid.GuardRun
