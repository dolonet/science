import Grid.GreedyRunMeter
import Grid.BudgetRunPolynomial

/-! One polynomial allowance for reading the input, enumerating and
selecting placed searches, and writing every output bit. -/
namespace Grid.GreedyRun
open Verifier.Loop BudgetVerify BudgetRun

def printCap (d L : ℕ) : ℕ := L*stride L*(L+16*(L+1)^2*(d+1)^2+5)+2

theorem box_visits (x : Box) (full : Bool) :
    (runBox x full).visits ≤ planCharge x.sides.length x.rows.length +
      printCap x.sides.length x.rows.length := by
  obtain ⟨_,_,_,_,_,hr,_⟩ := plan_result x full
  rw [← x.full_rows] at hr
  unfold runBox printCap
  apply Nat.add_le_add_left
  apply (printPlan_visits _ _).trans
  have hn := cell_input_bound x
  have hN := Nat.add_le_add_right hn 1
  have hs : stride (volume x.h) ≤ stride x.rows.length := by
    unfold stride
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 hn) (Nat.mul_le_mul hn hn)
  have hf : fieldCharge x ≤ 16*(x.rows.length+1)^2*(x.sides.length+1)^2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hN 2))
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul hr hs)
    (Nat.add_le_add_right (Nat.add_le_add hr hf) 5)) 2

private theorem print_mono {d L d' L' : ℕ} (hd : d ≤ d') (hl : L ≤ L') :
    printCap d L ≤ printCap d' L' := by
  unfold printCap stride
  gcongr

private theorem plan_mono {d L d' L' : ℕ} (hd : d ≤ d') (hl : L ≤ L') :
    planCharge d L ≤ planCharge d' L' := by
  unfold planCharge widthCharge prepCap selectCap
  gcongr

private theorem plan_bound : HasBound planCharge := by
  have d := bound_first
  have L := bound_second
  have D := bound_add d (bound_const 1)
  have P := bound_add L (bound_const 1)
  have L₂ := bound_pow 2 L
  have L₃ := bound_pow 3 L
  have w := bound_mul (bound_mul (bound_const 64) (bound_pow 3 D)) (bound_pow 3 P)
  have s := bound_mul L (bound_add (bound_add L L) (bound_const 3))
  have a := bound_mul (bound_mul (bound_const 2) L) P
  have b := bound_mul L₃ P
  have c := bound_mul (bound_mul (bound_const 2) L₂) P
  have e := bound_mul L₃ (bound_add (bound_add (bound_mul (bound_const 2) P) (bound_pow 3 P))
    (bound_mul (bound_mul (bound_const 2) L) P))
  have prep := bound_add (bound_add (bound_add a b) c) e
  have sel := bound_add (bound_add (bound_mul L₃ (bound_mul (bound_mul L L) L)) (bound_mul L₃ L))
    (bound_mul L (bound_add (bound_mul L (bound_add (bound_mul (bound_const 2) L₃)
      (bound_const 2))) (bound_const 1)))
  exact bound_mul w (bound_add (bound_add (bound_add (bound_add s prep) sel) (bound_pow 5 L)) (bound_const 1))

private theorem print_bound : HasBound printCap := by
  have d := bound_first
  have L := bound_second
  have D := bound_add d (bound_const 1)
  have P := bound_add L (bound_const 1)
  have s := bound_add (bound_mul (bound_const 2) L) (bound_mul L L)
  have f := bound_mul (bound_mul (bound_const 16) (bound_pow 2 P)) (bound_pow 2 D)
  exact bound_add (bound_mul (bound_mul L s) (bound_add (bound_add L f) (bound_const 5))) (bound_const 2)

def rawCap (L : ℕ) : ℕ := 56*(L+1)^2+planCharge L L+printCap L L

theorem run_visits (full : Bool) (bits : List Bool) :
    (run full bits).visits ≤ rawCap bits.length := by
  have hp := rectMeter_cost bits
  simp only [run,rawCap]
  cases h : (rectMeter bits).1 with
  | none =>
    exact hp.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  | some x =>
    obtain ⟨hd,_,hL⟩ := readRect_dimensions ((rectMeter_value bits) ▸ h)
    have hb := (box_visits x full).trans (Nat.add_le_add (plan_mono hd hL) (print_mono hd hL))
    exact (Nat.add_le_add hp hb).trans_eq (Nat.add_assoc ..).symm

theorem run_polynomial :
    ∃ K d : ℕ, ∀ full bits, (run full bits).visits ≤ K*(bits.length+1)^d := by
  have h := bound_add (bound_mul (bound_const 56) (bound_pow 2 (bound_add bound_first (bound_const 1))))
    (bound_add plan_bound print_bound)
  obtain ⟨C,e,h⟩ := h
  refine ⟨C*2^e,e,fun full bits => ?_⟩
  have hL : bits.length+bits.length+1 ≤ 2*(bits.length+1) := by omega
  have hc : rawCap bits.length ≤ C*(bits.length+bits.length+1)^e := by
    rw [rawCap,Nat.add_assoc]
    exact h bits.length bits.length
  calc
    _ ≤ rawCap bits.length := run_visits full bits
    _ ≤ C*(2*(bits.length+1))^e := hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL e))
    _ = _ := by rw [Nat.mul_pow,Nat.mul_assoc]

/-- The nonnegative input budget is ignored in the optimization problem.
Every emitted rule is recovered by the verifier's evidence reader, and
both the approximation factor and a polynomial bound hold uniformly. -/
theorem rectangular_approximation :
    ∃ K d : ℕ, ∀ full bits,
      (run full bits).visits ≤ K*(bits.length+1)^d ∧
      ∀ x, readRect bits = some x →
        ∃ out, (run full bits).value = some out ∧ PrintedApprox x full out := by
  obtain ⟨K,d,h⟩ := run_polynomial
  exact ⟨K,d,fun full bits => ⟨h full bits,fun _ => run_correct full⟩⟩

end Grid.GreedyRun
