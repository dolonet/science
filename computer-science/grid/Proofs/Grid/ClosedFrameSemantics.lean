import Grid.ClosedShortCopy

/-! Untouched work tapes can be changed without affecting an execution.
In particular the bootstrap's short tape can remain short once its
length and value have been copied to full-width registers. -/
namespace Grid.Closed
open Code

private theorem or_false_iff (a b : Bool) : (a || b) = false ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> simp

def Head.uses (i : Fin r) : Head r → Bool
  | .input => false
  | .work j => decide (i = j)

def Test.uses (i : Fin r) : Test r → Bool
  | .first h | .endmark h | .bit h => h.uses i
  | .not p => p.uses i
  | .and p q => p.uses i || q.uses i

def Atom.uses (i : Fin r) : Atom r → Bool
  | .move h _ => h.uses i
  | .put j _ | .extend j => decide (i = j)
  | .emit _ => false

def Code.uses (i : Fin r) : Code r → Bool
  | .skip => false
  | .atom a => a.uses i
  | .seq p q => p.uses i || q.uses i
  | .branch b p q => b.uses i || (p.uses i || q.uses i)
  | .repeatWhile b p => b.uses i || p.uses i

theorem Head.get_replace (s : Store r) (i : Fin r) (t : Tape) (h : Head r) (hh : h.uses i = false) :
    h.get (s.replace i t) = h.get s := by
  cases h with
  | input => rfl
  | work j =>
    have he : i ≠ j := by simpa [Head.uses] using hh
    exact Store.work_replace_other _ _ _ _ (Ne.symm he)

theorem Test.eval_replace (s : Store r) (i : Fin r) (t : Tape) (b : Test r) (hb : b.uses i = false) :
    b.eval (s.replace i t) = b.eval s := by
  induction b with
  | first h => simp only [Test.eval,Head.get_replace _ _ _ _ hb]
  | endmark h => simp only [Test.eval,Head.get_replace _ _ _ _ hb]
  | bit h => simp only [Test.eval,Head.get_replace _ _ _ _ hb]
  | not p ih => simp only [Test.eval,ih hb]
  | and p q hp hq =>
    rw [Test.uses,or_false_iff] at hb
    simp only [Test.eval,hp hb.1,hq hb.2]

theorem Atom.next_replace (s : Store r) (i : Fin r) (t : Tape) (a : Atom r) (ha : a.uses i = false) :
    a.next (s.replace i t) = (a.next s).replace i t := by
  cases a with
  | emit _ => rfl
  | move h d =>
    cases h with
    | input => rfl
    | work j =>
      have hn : i ≠ j := by simpa [Atom.uses,Head.uses] using ha
      simp only [Atom.next,Store.work_replace_other _ _ _ _ (Ne.symm hn)]
      exact Store.setHead_comm s (.work i) (.work j) _ _ (fun h => hn (Head.work.inj h))
  | put j b =>
    have hn : i ≠ j := by simpa [Atom.uses] using ha
    simp only [Atom.next,Store.work_replace_other _ _ _ _ (Ne.symm hn)]
    exact Store.setHead_comm s (.work i) (.work j) _ _ (fun h => hn (Head.work.inj h))
  | extend j =>
    have hn : i ≠ j := by simpa [Atom.uses] using ha
    simp only [Atom.next,Store.work_replace_other _ _ _ _ (Ne.symm hn)]
    exact Store.setHead_comm s (.work i) (.work j) _ _ (fun h => hn (Head.work.inj h))

theorem Code.Eval.keep {p : Code r} {s u : Store r} {out : List Bool} (h : Eval p s out u)
    (i : Fin r) (t : Tape) (hp : p.uses i = false) : Eval p (s.replace i t) out (u.replace i t) := by
  induction h with
  | skip => exact .skip _
  | atom a s =>
    rw [← Atom.next_replace s i t a hp]
    exact .atom _ _
  | seq _ _ h₁ h₂ =>
    rw [Code.uses,or_false_iff] at hp
    exact (h₁ hp.1).seq (h₂ hp.2)
  | yes hb _ h₁ =>
    rw [Code.uses,or_false_iff,or_false_iff] at hp
    exact .yes ((Test.eval_replace _ _ _ _ hp.1).trans hb) (h₁ hp.2.1)
  | no hb _ h₂ =>
    rw [Code.uses,or_false_iff,or_false_iff] at hp
    exact .no ((Test.eval_replace _ _ _ _ hp.1).trans hb) (h₂ hp.2.2)
  | stop hb =>
    rw [Code.uses,or_false_iff] at hp
    exact .stop ((Test.eval_replace _ _ _ _ hp.1).trans hb)
  | again hb _ _ h₁ h₂ =>
    have ha := hp
    rw [Code.uses,or_false_iff] at ha
    exact .again ((Test.eval_replace _ _ _ _ ha.1).trans hb) (h₁ ha.2) (h₂ hp)

end Grid.Closed
