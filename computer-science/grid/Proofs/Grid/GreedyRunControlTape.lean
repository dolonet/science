import Grid.GreedyRunControl
import Grid.GreedyRunVirtualView

/-! Extensional tape views ignore unused blank cells in the concrete
zipper. A write changes precisely the current absolute cell. -/
namespace Grid.GreedyRun.Control
open ApproxRun

variable {α : Type}

def Tape.observe (blank : α) (t : Tape α) : ℤ → α
  | .ofNat 0 => t.cell
  | .ofNat (k+1) => (t.right.get? k).getD blank
  | .negSucc k => (t.left.get? k).getD blank

private theorem at_head (blank : α) (w : List α) : w.headD blank = (w.get? 0).getD blank := by
  cases w <;> rfl

private theorem at_tail (w : List α) (k : ℕ) : w.tail.get? k = w.get? (k+1) := by
  cases w <;> rfl

theorem Tape.observe_move (a : α) (h : Tape α) (i : ℤ) (mv : Move) :
    (h.move a mv).observe a i = h.observe a (i+Virtual.offset mv) := by
  cases mv with
  | stay => simp [Virtual.offset,Tape.move]
  | left =>
    cases i with
    | ofNat i =>
      rcases i with _|(_|i)
      · simpa only [Tape.move,observe,Virtual.offset] using at_head a h.left
      · rfl
      · have h' : ((i+1+1:ℕ):ℤ)+Virtual.offset .left = ((i+1:ℕ):ℤ) := by simp [Virtual.offset]
        rw [Int.ofNat_eq_coe,h']
        rfl
    | negSucc i =>
      have h' : Int.negSucc i+Virtual.offset .left = Int.negSucc (i+1) := by
        simp [Virtual.offset,Int.negSucc_eq]
        omega
      rw [h']
      exact congrArg (·.getD a) (at_tail h.left i)
  | right =>
    cases i with
    | ofNat i =>
      cases i with
      | zero => simpa only [Tape.move,observe,Virtual.offset] using at_head a h.right
      | succ i =>
        have h' : ((i+1:ℕ):ℤ)+Virtual.offset .right = ((i+1+1:ℕ):ℤ) := by simp [Virtual.offset]
        rw [Int.ofNat_eq_coe,h']
        exact congrArg (·.getD a) (at_tail h.right i)
    | negSucc i =>
      cases i with
      | zero => rfl
      | succ i =>
        have h' : Int.negSucc (i+1)+Virtual.offset .right = Int.negSucc i := by
          simp [Virtual.offset,Int.negSucc_eq]
        rw [h']
        rfl

def assign (f : ℤ → α) (p : ℤ) (x : α) (q : ℤ) : α := if q = p then x else f q

@[simp] theorem assign_same (f : ℤ → α) (p : ℤ) (x : α) : assign f p x p = x := by simp [assign]

def Stored (blank : α) (f : ℤ → α) (p : ℤ) (t : Tape α) :=
  ∀ r, t.observe blank r = f (p+r)

namespace Stored
variable {blank : α} {f : ℤ → α} {p : ℤ} {t : Tape α}

theorem at_cell (h : Stored blank f p t) : t.cell = f p := by simpa [Tape.observe] using h 0

theorem move (h : Stored blank f p t) (m : Move) :
    Stored blank f (p+Virtual.offset m) (t.move blank m) := by
  intro r
  rw [Tape.observe_move,h]
  congr 1
  omega

theorem write (h : Stored blank f p t) (x : α) :
    Stored blank (assign f p x) p {t with cell := x} := by
  intro r
  cases r with
  | ofNat r =>
    cases r with
    | zero => simp [Tape.observe,assign]
    | succ r =>
      have he : ¬ p+Int.ofNat (r+1) = p := by rw [Int.ofNat_eq_coe]; omega
      simpa only [assign,Tape.observe,if_neg he] using h (Int.ofNat (r+1))
  | negSucc r =>
    have he : ¬ p+Int.negSucc r = p := by have := Int.negSucc_lt_zero r; omega
    simpa only [assign,Tape.observe,if_neg he] using h (Int.negSucc r)

theorem empty (blank : α) : Stored blank (fun _ => blank) 0 (Tape.empty blank) := by
  intro i
  cases i with
  | ofNat i => cases i <;> rfl
  | negSucc i => rfl

theorem equivAt (h : Stored blank f p t) (q : ℤ) : t.observe blank (q-p) = f q := by
  have he : p+(q-p) = q := by omega
  simpa only [he] using h (q-p)

end Stored
end Grid.GreedyRun.Control
