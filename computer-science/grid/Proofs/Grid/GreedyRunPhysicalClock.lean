import Grid.GreedyRunPhysicalBranch

/-! Compose the bounded controller, the physical stack simulation and
the binary block compiler into a polynomial clock. -/
namespace Grid.GreedyRun.Physical
open ApproxRun Control BudgetRun
open Capture (tracks)

def labelCode (cap : ℕ) (C : Catalogue) (M : BitMachine) : FiniteCode (Label cap C M) :=
  inferInstance

def lowered (cap : ℕ) (C : Catalogue) (M : BitMachine) : BitMachine :=
  @Stacks.toBit (Label cap C M) Mark tracks (labelCode cap C M) inferInstance (machine cap C M)

def physicalClock (cap : ℕ) (C : Catalogue) (c d L : ℕ) :=
  Stacks.tapeClock (stageClock cap C c d L)*(1+3*BlockCode.width (Stacks.Cell Mark tracks))

private theorem stage_bound (cap : ℕ) (C : Catalogue) (c d : ℕ) :
    HasBound (fun L _ => stageClock cap C c d L) := by
  have L := bound_first
  have R : HasBound (fun l _ => suppliedBudget c d l) :=
    bound_mul (bound_const c) (bound_pow d (bound_add (bound_mul (bound_const 4) L) (bound_const 1)))
  have countB : HasBound (fun l _ => arityClock l) :=
    bound_add (bound_add (bound_mul L (bound_add (bound_mul (bound_const 4) L) (bound_const 5)))
      (bound_mul (bound_const 2) L)) (bound_const 2)
  have w := bound_add L (bound_const 1)
  have frameB : HasBound (fun l _ => l*(10*(l+1)+17)+6*(l+1)+13) :=
    bound_add (bound_add (bound_mul L (bound_add (bound_mul (bound_const 10) w) (bound_const 17)))
      (bound_mul (bound_const 6) w)) (bound_const 13)
  have startB := bound_add (bound_add (bound_mul L (bound_add (bound_mul (bound_const 4) L) (bound_const 6)))
    (bound_const 1)) (bound_const 1)
  have headerB := bound_add (bound_add (bound_mul (bound_const 9) L) (bound_mul (bound_const 3) R)) (bound_const 17)
  have tailB := bound_add (bound_mul R frameB) (bound_const 1)
  have writerB : HasBound (fun l _ => finishClock l (suppliedBudget c d l)) :=
    bound_add (bound_add (bound_add startB headerB) (bound_const 1)) tailB
  have optimizerB := bound_add (bound_add (bound_mul (bound_const 8) R) (bound_const 2)) writerB
  exact bound_add (bound_add countB (bound_const (smallClock cap C))) optimizerB

theorem physical_bound (cap : ℕ) (C : Catalogue) (c d : ℕ) :
    ∃ K e : ℕ, ∀ L, physicalClock cap C c d L ≤ K*(L+1)^e := by
  have b := stage_bound cap C c d
  have tape := bound_add (bound_const 1) (bound_mul b (bound_add (bound_mul (bound_const 2) b) (bound_const 4)))
  have hb : HasBound (fun L _ => physicalClock cap C c d L) :=
    bound_mul tape (bound_const (1+3*BlockCode.width (Stacks.Cell Mark tracks)))
  obtain ⟨K,e,h⟩ := hb
  exact ⟨K,e,fun L => by simpa only [Nat.add_zero] using h L 0⟩

end Grid.GreedyRun.Physical
