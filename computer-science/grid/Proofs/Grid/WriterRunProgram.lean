import Grid.WriterRunLoops

/-! Scoped register programs. The ordinary interpreter discards scope
marks. The audit interpreter follows the same continuations and adds the
whole active caller frame at entry and at every event of the callee. The
trace is a proof observation and is not allocated by the ordinary runner. -/
namespace Grid.WriterRun
open Grid.CircuitRun

structure Frame (w : ℕ) where
  saved : List (Word w)
  flags : List Bool

def Frame.bits {w : ℕ} (a : Frame w) : ℕ := a.saved.length*w+a.flags.length

inductive Program (w : ℕ) : Type → Type 1
  | done {α : Type} : α → Program w α
  | thenDo {α β : Type} : Program w α → (α → Program w β) → Program w β
  | scope {α : Type} : Frame w → Program w α → Program w α
  | compute {α : Type} : (Unit → α) → Program w α

namespace Program

def value {w : ℕ} : {α : Type} → Program w α → α
  | _, .done a => a
  | _, .compute f => f ()
  | _, .thenDo p k => value (k (value p))
  | _, .scope _ p => value p

/-- The first coordinate counts every retained frame. The trace records
widths in bits, so proof observers need not serialize the register data. -/
def audit {w : ℕ} : {α : Type} → Program w α → ℕ → α × List ℕ
  | _, .done a, n => (a,[n])
  | _, .compute f, n => (f (),[n])
  | _, .thenDo p k, n =>
    let x := audit p n
    let y := audit (k x.1) n
    (y.1,x.2 ++ y.2)
  | _, .scope a p, n => audit p (n+a.bits)

@[simp] theorem audit_value {w : ℕ} {α : Type} (p : Program w α) (n : ℕ) :
    (audit p n).1 = value p := by
  induction p generalizing n with
  | done _ => rfl
  | compute _ => rfl
  | thenDo p k hp hk => simp only [audit, value, hp, hk]
  | scope _ _ ih => exact ih _

abbrev Within {w : ℕ} {α : Type} (p : Program w α) (c : ℕ) : Prop :=
  ∀ n k, k ∈ (audit p n).2 → k ≤ n + c

theorem done_within {w : ℕ} {α : Type} (a : α) : Within (.done (w := w) a) 0 := by
  intro n k h
  have he : k = n := by simpa [audit] using h
  omega

theorem compute_within {w : ℕ} {α : Type} (f : Unit → α) : Within (.compute (w := w) f) 0 := by
  intro n k h
  have he : k = n := by simpa [audit] using h
  omega

@[simp] theorem value_scope {w : ℕ} {α : Type} (f : Frame w) (p : Program w α) :
    value (.scope f p) = value p := rfl

@[simp] theorem value_then {w : ℕ} {α β : Type} (p : Program w α) (k : α → Program w β) :
    value (.thenDo p k) = value (k (value p)) := rfl

theorem scope_within {w : ℕ} {α : Type} (a : Frame w) {p : Program w α} {c : ℕ}
    (h : Within p c) : Within (.scope a p) (a.bits+c) := by
  intro n k hk
  exact Nat.add_assoc n a.bits c ▸ h (n+a.bits) k hk

theorem then_within {w : ℕ} {α β : Type} {p : Program w α} {k : α → Program w β}
    {c : ℕ} (hp : Within p c) (hk : Within (k (value p)) c) : Within (.thenDo p k) c := by
  intro n j hj
  simp only [audit, audit_value, List.mem_append] at hj
  exact hj.elim (hp n j) (hk n j)

theorem widen {w : ℕ} {α : Type} {p : Program w α} {a b : ℕ} (h : Within p a) (hle : a ≤ b) :
    Within p b := fun n k hk => (h n k hk).trans (Nat.add_le_add_left hle n)

def atomic {w : ℕ} {α : Type} (f : Frame w) (step : Unit → α) : Program w α :=
  .scope f (.compute step)

@[simp] theorem value_atomic {w : ℕ} {α : Type} (f : Frame w) (step : Unit → α) :
    value (atomic f step) = step () := rfl

theorem atomic_within {w : ℕ} {α : Type} (f : Frame w) (step : Unit → α) :
    Within (atomic f step) f.bits := by
  simpa only [Nat.add_zero] using scope_within f (compute_within (w := w) step)

end Program

/-- A frame carrying only exact-length register words. The additional
bits are finite control and branch flags. -/
def bank {w : ℕ} (words : List (Word w)) (flags : List Bool := []) : Frame w := ⟨words,flags⟩

@[simp] theorem bank_bits {w : ℕ} (words : List (Word w)) (flags : List Bool) :
    (bank words flags).bits = words.length*w+flags.length := rfl

end Grid.WriterRun
