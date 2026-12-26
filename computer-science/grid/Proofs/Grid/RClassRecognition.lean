import Grid.RClassCaps
import Grid.RegisterDecision
import Grid.RFinite

/-! Class membership for all deterministic and counterexample engines.
The recognition theorem supplies the exact polarity, including malformed
inputs. The verifier checks the wire certificate limit explicitly. -/
namespace Grid.RClass
open FiniteProgram Languages Physical Physical.Static Scan
open Recognize (Target TargetLanguage)
open Register (Procedure Recognizes initial)

def registerVerifier {e : Engine} (p : Procedure e) (g : ℕ) : Bits × Bits → Bool :=
  guarded (fun m => Wire.certificateLimit m g) (fun z => (p.eval (initial z.1) z.2).1)

theorem registerVerifier_code {e : Engine} (p : Procedure e) (h : e ≠ .path) (g : ℕ) :
    Realized (registerVerifier p g) :=
  guarded_code (wire_limit_code g) (Register.RFinite.lower p h)

theorem registerVerifier_exact {e : Engine} (p : Procedure e) (g : ℕ) (x w : Bits) :
    registerVerifier p g (x,w) = true ↔ w.length ≤ Wire.certificateLimit x.length g ∧
      (p.eval (initial x) w).1 = true :=
  guarded_spec _ _ _ _

theorem deterministic (bridge : DecisionBridge) {e : Engine} {g : ℕ} {L : Language}
    (h : e = .plain ∨ ∃ k, e = .horn k) (H : Recognizes e g L) : InP L := by
  obtain ⟨p,hp⟩ := H
  have he : e ≠ .path := by
    rcases h with (rfl | ⟨k,rfl⟩) <;> intro ev <;> cases ev
  have Eq x : registerVerifier p g (x,[]) = true ↔ L x := by
    rw [registerVerifier_exact]
    exact (and_iff_right (Nat.zero_le _)).trans ((hp x).2 h)
  exact (p_congr Eq).mp (bridge (registerVerifier_code p he g))

theorem negative (bridge : WitnessBridge) {g : ℕ} {L : Language}
    (H : Recognizes .counterexample g L) : InCoNP L := by
  obtain ⟨p,hp⟩ := H
  let f (z : Bits × Bits) := (p.eval (initial z.1) z.2).1
  have hf : Realized f := Register.RFinite.lower p (by intro ev; cases ev)
  have he := guarded_language bridge (wire_limit_code g) hf (16*4^g) (g+2) (wire_limit_le g)
  apply (np_congr ?_).mp he
  intro x
  exact (hp x).1

def comparisonGrade : Target → ℕ
  | .search .R => 31
  | .search .S => 32
  | .search .I => 33
  | .invariant => 23
  | .dictionary => 24

theorem comparison_grade (c : Signed.Case) (k : Target) :
    rank (Recognize.code (.inr c) k) = comparisonGrade k := by
  cases k with
  | search m => cases m <;> rfl
  | invariant => rfl
  | dictionary => rfl

theorem signs_horn (bridge : DecisionBridge) (a : ℕ) (k : Target) :
    InP (TargetLanguage (RectReader.signsAtMost (a+2) 1) k) := by
  have h : Recognizes (.horn .horn) (comparisonGrade k)
      (TargetLanguage (RectReader.signsAtMost (a+2) 1) k) := by
    simpa only [Physical.Static.machine,Physical.Static.compile,Limit.method,Limit.policy,signedMethod,mode,Scan.Case.engine,
      comparison_grade] using Register.recognition (.signs (a+2) 1) k
  exact deterministic bridge (.inr ⟨.horn,rfl⟩) h

theorem signs_dualHorn (bridge : DecisionBridge) (b : ℕ) (k : Target) :
    InP (TargetLanguage (RectReader.signsAtMost 1 (b+2)) k) := by
  have h : Recognizes (.horn .dualHorn) (comparisonGrade k)
      (TargetLanguage (RectReader.signsAtMost 1 (b+2)) k) := by
    simpa only [Physical.Static.machine,Physical.Static.compile,Limit.method,Limit.policy,signedMethod,mode,Scan.Case.engine,
      comparison_grade] using Register.recognition (.signs 1 (b+2)) k
  exact deterministic bridge (.inr ⟨.dualHorn,rfl⟩) h

theorem signs_counterexample (bridge : WitnessBridge) (a b : ℕ) (k : Target) :
    InCoNP (TargetLanguage (RectReader.signsAtMost (a+2) (b+2)) k) := by
  have h : Recognizes .counterexample (comparisonGrade k)
      (TargetLanguage (RectReader.signsAtMost (a+2) (b+2)) k) := by
    simpa only [Physical.Static.machine,Physical.Static.compile,Limit.method,Limit.policy,signedMethod,mode,Scan.Case.engine,
      comparison_grade] using Register.recognition (.signs (a+2) (b+2)) k
  exact negative bridge h

theorem widthThree (bridge : WitnessBridge) (k : Target) :
    InCoNP (TargetLanguage (RectReader.widthAtMost 3) k) := by
  have h : Recognizes .counterexample (comparisonGrade k)
      (TargetLanguage (RectReader.widthAtMost 3) k) := by
    simpa only [Physical.Static.machine,Physical.Static.compile,Limit.method,Limit.policy,mode,Scan.Case.engine,
      comparison_grade] using Register.recognition .widthThree k
  exact negative bridge h

theorem arbitraryWidth (bridge : WitnessBridge) (k : Target) :
    InCoNP (TargetLanguage RectReader.anyWidth k) := by
  have h : Recognizes .counterexample (comparisonGrade k) (TargetLanguage RectReader.anyWidth k) := by
    simpa only [Physical.Static.machine,Physical.Static.compile,Limit.method,Limit.policy,mode,Scan.Case.engine,
      comparison_grade] using Register.recognition .any k
  exact negative bridge h

end Grid.RClass
