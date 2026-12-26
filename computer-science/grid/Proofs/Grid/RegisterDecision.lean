import Grid.RegisterPath
import Grid.RGuardFields

/-! No parser, solver, geometric query or continuation is supplied
by the user. The program and its mode are fixed before the input. -/
namespace Grid.Register
open Physical Physical.Static Scan
open Recognize (Target TargetLanguage)

theorem calls (l : Limit) (e : Engine) : Consults l e := by
  cases e with
  | plain => exact plain_calls l
  | path => exact path_calls (RGuard.fields l)
  | counterexample => exact image_calls (RGuard.fields l)
  | horn k => exact horn_calls (RGuard.fields l) k

theorem finite (l : Limit) (e : Engine) (p : Program) :
    ∃ z : Procedure e, ∀ x w : Bits,
      (z.eval (initial x) w).1 = (compile l e p).eval x w := by
  simp only [Static.eval_eq]
  exact total (RGuard.fields l) (calls l e) p

def Recognizes (e : Engine) (g : ℕ) (L : Bits → Prop) : Prop :=
  ∃ z : Procedure e, ∀ x : Bits,
    ((∃ w : Bits, w.length ≤ Wire.certificateLimit x.length g ∧
        (z.eval (initial x) w).1 = true) ↔ sense e (L x)) ∧
    ((e = .plain ∨ ∃ h, e = .horn h) → ((z.eval (initial x) []).1 = true ↔ L x))

theorem recognition (l : Limit) (k : Target) :
    Recognizes (machine l k).engine (machine l k).grade (TargetLanguage l.policy k) := by
  obtain ⟨z,hz⟩ := finite l (mode l.method) (Recognize.code l.method k)
  refine ⟨z,fun x => ?_⟩
  have he (w : Bits) : (z.eval (initial x) w).1 = (machine l k).eval x w := hz x w
  simp only [he]
  exact exec l k x

theorem figure :
    ∃ z : Expr, ∀ x, z.test (initial x) = true ↔ Recognize.Yes RectReader.anyWidth Recognize.figure x :=
  whole (RGuard.fields _)

end Grid.Register
