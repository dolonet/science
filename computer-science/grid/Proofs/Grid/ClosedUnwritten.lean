import Grid.ClosedFrameSemantics
import Grid.ClosedRegisterModel

/-! Address analysis for write effects. Reading a work tape and moving
its head cannot change the digit word available in that bank. -/
namespace Grid.Closed
open Code

def Atom.writes (i : Fin r) : Atom r → Bool
  | .put j _ | .extend j => decide (i = j)
  | _ => false

def Code.writes (i : Fin r) : Code r → Bool
  | .skip => false
  | .atom a => a.writes i
  | .seq p q | .branch _ p q => p.writes i || q.writes i
  | .repeatWhile _ p => p.writes i

private theorem or_no_writes {p q : Bool} (h : (p || q) = false) : p = false ∧ q = false := by cases p <;> cases q <;> simp_all

theorem Atom.unwritten (s : Store r) (i : Fin r) (a : Atom r) (h : a.writes i = false) :
    ((a.next s).work i).bits = (s.work i).bits := by
  cases a with
  | emit _ => rfl
  | move j d =>
    cases j with
    | input => rfl
    | work j =>
      by_cases hj : i = j
      · subst j
        cases d <;> simp [Atom.next,Store.setHead]
      · simp [Atom.next,Store.setHead,Store.work_replace_other _ _ _ _ hj]
  | put j b =>
    have hj : i ≠ j := by simpa [Atom.writes] using h
    simp [Atom.next,Store.setHead,Store.work_replace_other _ _ _ _ hj]
  | extend j =>
    have hj : i ≠ j := by simpa [Atom.writes] using h
    simp [Atom.next,Store.setHead,Store.work_replace_other _ _ _ _ hj]

theorem Code.Eval.unwritten {p : Code r} {s u : Store r} {out : List Bool} (h : Eval p s out u)
    (i : Fin r) (hp : p.writes i = false) : (u.work i).bits = (s.work i).bits := by
  induction h with
  | skip => rfl
  | atom a s => exact a.unwritten s i hp
  | seq _ _ h₁ h₂ =>
    have hx := or_no_writes hp
    exact (h₂ hx.2).trans (h₁ hx.1)
  | yes _ _ h₁ => exact h₁ (or_no_writes hp).1
  | no _ _ h₂ => exact h₂ (or_no_writes hp).2
  | stop _ => rfl
  | again _ _ _ h₁ h₂ => exact (h₂ hp).trans (h₁ hp)

theorem Register.Changes.unwritten {p : Code r} {input : Tape} {w : ℕ} {u v : Register.Values r}
    {out : List Bool} (h : Register.Changes p input w v out u) (hv : Register.Fits v w)
    (hu : Register.Fits u w) (i : Fin r) (hi : p.writes i = false) : u i = v i := by
  have he : Register.digits w (u i) = Register.digits w (v i) := Code.Eval.unwritten h i hi
  simpa only [Register.digits_value _ _ (hv i),Register.digits_value _ _ (hu i)] using congrArg CircuitTape.littleValue he

end Grid.Closed
