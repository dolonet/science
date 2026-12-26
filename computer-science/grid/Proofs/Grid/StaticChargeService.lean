import Grid.StaticChargeJob

/-! A charge per actual inner call covers the complete clock for the
selected subroutine. This permits charging a dropped witness suffix
without storing a trace of past questions. -/
namespace Grid.Physical.Static.Charge
open Scan Direct Run
open Dispatch (Mark Stack Meter Machine)
variable {a b c e g h m t B d : ℕ}
variable (A : Input B d m t)

open Dispatch (steps)

def inner (M k : ℕ) := steps M 38 * stepLimit M k 0

def reply (u : Sub a b m t) (r : State a b) (l : Family) (j : Direct.Job m) :=
  Dispatch.output (job A u r l j (steps A.bits.length 38)).value.1

theorem reply_eq (u : Sub a b m t) (r : State a b) (l : Family) :
    reply A u r l = localAnswer A u r l := by
  funext j
  rw [reply,job_eq]
  rfl

theorem sufficient (ht : TrueInput A) (u : Sub a b m t) (r : State a b) (l : Family)
    (j : Direct.Job m) {k : ℕ} (h : calls r l ≤ k) :
    (job A u r l j (steps A.bits.length 38)).reads ≤ inner A.bits.length k :=
  job_cost A u r l j ht h _

def overhead (M : ℕ) := 2*Live.witnessCap M + 3*M + 4
def unitWork (M k : ℕ) := inner M k + 4*M + 5
def tariff (M k : ℕ) := overhead M + Fetch.jobCap M * unitWork M k

def service (e : Engine) (k : ℕ) : Caller m t :=
  fun u r l s =>
    let z := localCallMeter (reply A u r l) e s
    let baseCost := 2*callWitnessBits m e + 3*m + 4
    ⟨z.value,baseCost+z.reads*unitWork A.bits.length k⟩

theorem service_eq (e : Engine) (k : ℕ) :
    @Eq (Oracle m t) (action (service A e k)) (invoke A e) := by
  funext a b u r l s
  change (localCallMeter (reply A u r l) e s).value = _
  rw [reply_eq]
  rfl

theorem span_bound (e : Engine) {M : ℕ} (hm : m ≤ M) :
    callWitnessBits m e ≤ Live.witnessCap M := by
  cases e with
  | plain | horn => exact Nat.zero_le _
  | path =>
    rw [callWitnessBits,callSpan,callDigits,CircuitRun.binarySize_spec,Live.witnessCap]
    exact Nat.mul_le_mul ((Nat.add_le_add_right (BookTape.size_le_nat _) _).trans (by omega))
      (by omega)
  | counterexample =>
    rw [callWitnessBits,Live.witnessCap]
    exact (by omega : m ≤ 2*M+4).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem service_bound (ht : TrueInput A) (e : Engine) (k : ℕ) :
    CallsFit (service A e k) calls k (tariff A.bits.length k) := by
  intro a b u r l s _
  have hm := A.cells.trans ht.1
  have hh : Fetch.jobCap m ≤ Fetch.jobCap A.bits.length := by unfold Fetch.jobCap; gcongr
  have hc := span_bound e hm
  exact Nat.add_le_add (show 2*callWitnessBits m e+3*m+4 ≤ overhead A.bits.length by
      unfold overhead; omega)
    (Nat.mul_le_mul_right _ ((localCall_read_bound _ e s).trans hh))

end Grid.Physical.Static.Charge
