import Grid.StaticBinaryInput

/-! Recognition from one bit string. The same run rejects malformed
descriptions, executes the nested tests on valid ones and supplies a
polynomial budget for movement and the read-only witness. -/
namespace Grid.Physical.Static.Binary
open Scan Direct Run Charge
open Dispatch (Meter)
open GuardRun (fixedPolicy readScan readScan_value)
open BookTape (Layout)
variable (P : File) (x w : List Bool)

open BudgetRun
open GuardRun (readCap policyCap read_polynomial policy_polynomial)

def limit (P : File) (M : ℕ) :=
  readCap (policyCap P.limit) M + 1 + reserve M P

theorem limit_poly : ∃ K e : ℕ, ∀ M, limit P M ≤ K*(M+1)^e := by
  obtain ⟨C,d,h⟩ := polynomial P
  have hr : HasBound (fun M _ => reserve M P) :=
    ⟨C,d,fun a b => (h a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩
  obtain ⟨K,e,hK⟩ := bound_add (read_polynomial (policy_polynomial P.limit)) hr
  exact ⟨K,e,fun M => hK M 0⟩

theorem run_bound :
    (run P x w).reads + Wire.certificateLimit x.length P.grade ≤ limit P x.length := by
  change (guard P x).visits + 1 + (launch P x w).reads + _ ≤ _
  rw [launch_eq,Nat.add_assoc]
  apply Nat.add_le_add (GuardRun.run_visits P.limit x)
  exact Nat.add_le_add_right ((afterGuard_bound P x w).trans
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))) _

def resource (P : File) :=
  ∃ K e C : ℕ, ∀ x w : List Bool,
    (run P x w).reads + Wire.certificateLimit x.length P.grade ≤ K*(x.length+1)^e ∧
    reserve x.length P ≤ K*(x.length+1)^e ∧
    scalar x.length P K e ≤ C*(x.length+2).size

theorem resources : resource P := by
  obtain ⟨K,e,h⟩ := limit_poly P
  obtain ⟨C,hC⟩ := scalar_log P K e
  exact ⟨K,e,C,fun x w => ⟨(run_bound P x w).trans (h _),(Nat.le_add_left _ _).trans
    (h x.length),hC _⟩⟩

def accepts (P : File) (x : List Bool) :=
  ∃ w : List Bool, w.length ≤ Wire.certificateLimit x.length P.grade ∧ (run P x w).value = true

theorem recognition (l : Limit) (k : Recognize.Target) :
    let Q := machine l k
    resource Q ∧ ∀ x, (accepts Q x ↔ sense Q.engine (Recognize.TargetLanguage l.policy k x)) ∧
      ((Q.engine = .plain ∨ ∃ h, Q.engine = .horn h) →
        ((run Q x []).value = true ↔ Recognize.TargetLanguage l.policy k x)) := by
  refine ⟨resources _,fun y => ?_⟩
  simp only [accepts,run_eq]
  exact exec l k y

theorem figure :
    resource figureFile ∧ ∀ x,
      (run figureFile x []).value = true ↔ Recognize.Yes RectReader.anyWidth Recognize.figure x := by
  refine ⟨resources _,fun y => ?_⟩
  rw [run_eq]; exact figure_exec y

end Grid.Physical.Static.Binary
