import Grid.LPathTotal
import Grid.TrackGraph

/-! The upper half of the two logarithmic nondeterministic cases.
The carrier of the input language is all finite bit strings. -/
namespace Grid.LPath
open Closed Closed.Register LBank
open Grid.Register (Expr Procedure)
open Grid.Register.RSpace
open BudgetRun
open Scan (Engine)
variable {r b : ℕ}
open Physical (ReaderStep combine)
variable {v u t : File r} {x y z tail : Stream} {e : Env b}

open Grid.Register (initial Recognizes)
open Physical Physical.Wire Static Scan Recognize

def FromTotal : Prop :=
  ∀ {r : ℕ} (p : Choice.Script r) (test : Closed.Test r) (f : Stream → Stream → Bool),
    (∃ K : ℕ, ∀ x w, ∃ t tail, Choice.Eval p (Store.start r x) w t tail ∧
      test.eval t = f x w ∧ ∀ i, (t.work i).size ≤ K*LogGraph.logWidth x.length) →
    ∃ q c, ∃ P : TrackGraph.Program r q c,
      P.LogBound ∧ ∀ x, P.Accepts x ↔ ∃ w, f x w = true

theorem answer_iff (p : Procedure .path) (g : ℕ) (x : Stream) :
    (∃ w, answer p g x w = true) ↔
      ∃ w : Stream, w.length ≤ certificateLimit x.length g ∧ (p.eval (initial x) w).1 = true := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_,List.length_take_le _ _,hw⟩
  · rintro ⟨w,hl,hw⟩
    exact ⟨w,by rwa [answer,List.take_all_of_le hl]⟩

theorem inNL (paths : Paths) (bridge : FromTotal) {g : ℕ} {L : Languages.Language}
    (h : Recognizes .path g L) : Languages.InNL L := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨r,c,t,ht⟩ := total (built paths p rfl) g
  obtain ⟨q,j,P,hb,ha⟩ := bridge c t (answer p g) ht
  apply TrackGraph.inNL P hb
  intro x
  rw [ha,answer_iff,(hp x).1]
  rfl

theorem upper (paths : Paths) (bridge : FromTotal) (k : Target) :
    Languages.InNL (TargetLanguage (RectReader.widthAtMost 2) k) ∧
      Languages.InNL (TargetLanguage (RectReader.signsAtMost 1 1) k) := by
  constructor
  · exact inNL paths bridge (Register.recognition .widthTwo k)
  · exact inNL paths bridge (Register.recognition (.signs 1 1) k)

end Grid.LPath
