import Grid.StaticChargeService

/-! Running the outer code with its metered inner service.
The entire movement bound is uniform before input and witness. -/
namespace Grid.Physical.Static.Charge
open Scan Direct Run
open Dispatch (Mark Stack Meter Machine)
variable {a b c e g h m t B d : ℕ}
variable (A : Input B d m t)

open Dispatch (steps)

theorem empty_get : get (m:=m) [] = fun _ => false := by
  funext _; simp [get]

def prefixCost (P : File) (w : List Bool) (i : ℕ) :=
  count A [] (service A P.engine (sizeCode P.root)) (first P.root) i (.enter [],w) 0

theorem prefix_eq (P : File) (w : List Bool) (i : ℕ) :
    (prefixCost A P w i).value = untilReturn A (fun _ => false) (base A)
      (invoke A P.engine) (first P.root) i (.enter [],w) := by
  rw [prefixCost,count_eq,empty_get,service_eq]

def perStep (M k : ℕ) := stepLimit M k (tariff M k)

theorem prefix_bound (ht : TrueInput A) (P : File) (w : List Bool) (i : ℕ) :
    (prefixCost A P w i).reads ≤ i*perStep A.bits.length (sizeCode P.root) := by
  have hh (n : ℕ) :
      Dispatch.depth (Run.drive A (get []) (base A) (action (service A P.engine (sizeCode P.root)))
        (first P.root) n (.enter [],w)).1 ≤ sizeCode P.root := by
    rw [service_eq,direct_drive _ _ _ _ (solve A)]
    exact (drive_bound A _ _ _ (invocation A _) (first P.root) n w).trans (Nat.le_add_right ..)
  exact (count_bound A [] _ (first P.root) ht i _ 0 calls
    (Nat.le_add_left _ _) (service_bound A ht P.engine (sizeCode P.root)) hh).trans_eq
      (Nat.zero_add _)

def compute (P : File) (w : List Bool) : Meter Bool :=
  let z := prefixCost A P w (steps A.bits.length P.grade)
  ⟨Dispatch.output z.value.1,z.reads⟩

def computeBound (M : ℕ) (P : File) :=
  steps M P.grade * perStep M (sizeCode P.root)

theorem compute_bound (ht : TrueInput A) (P : File) (w : List Bool) :
    (compute A P w).reads ≤ computeBound A.bits.length P := prefix_bound A ht P w _

end Grid.Physical.Static.Charge
