import Grid.PlainRunScalar
import Grid.PlainRunPrefix

/-! The one-sign recognition problems and the unrestricted whole-figure
problem halt on all binary inputs under the same read-only-input machine
model as the nondeterministic lower bounds. -/
namespace Grid.PlainRun

open Physical Physical.Static Scan
open Register (Expr Recognizes initial)
open Recognize (Target TargetLanguage)

theorem expression (e : Expr) {L : Languages.Language}
    (H : ∀ x, e.test (initial x) = true ↔ L x) : Decides L := by
  obtain ⟨q,a,M,hd,hh,he⟩ := scalar e
  exact ⟨q,a,M,hd,hh,fun x => (H x).symm.trans (he x)⟩

theorem plain {g : ℕ} {L : Languages.Language} (H : Recognizes .plain g L) : Decides L := by
  obtain ⟨p,hp⟩ := H
  apply expression (Register.plain p)
  intro x
  simpa only [Register.plain_eq,ReaderStep.bit] using (hp x).2 (.inl rfl)

theorem signs_mode {p q : ℕ} (h : min p q = 0) : mode (signedMethod p q) = .plain := by
  rcases Nat.min_eq_zero_iff.mp h with rfl | rfl
  · rfl
  · cases p with
    | zero => rfl
    | succ p => cases p <;> rfl

theorem signs {p q : ℕ} (h : min p q = 0) (k : Target) :
    Decides (TargetLanguage (RectReader.signsAtMost p q) k) := by
  have H := Register.recognition (.signs p q) k
  simp only [Physical.Static.machine,Physical.Static.compile,Limit.method,Limit.policy,signs_mode h] at H
  exact plain H

theorem figure : Decides (Recognize.Yes RectReader.anyWidth Recognize.figure) := by
  obtain ⟨e,he⟩ := Register.figure
  exact expression e he

end Grid.PlainRun
