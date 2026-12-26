import Grid.WriterRunALU

/-! A source word and an adapter word may use different widths. The
callee's frame embeds into the caller's bit workspace without widening
its stored scalars or losing any of its control bits. -/
namespace Grid.WriterRun.Program
open Grid.CircuitRun

def Frame.embed {u : ℕ} (a : Grid.WriterRun.Frame u) (w : ℕ) : Grid.WriterRun.Frame w :=
  bank [] (serializeWords a.saved ++ a.flags)

@[simp] theorem Frame.embed_bits {u w : ℕ} (a : Grid.WriterRun.Frame u) :
    (Frame.embed a w).bits = a.bits := by
  rw [Frame.embed, bank_bits]
  simp [Grid.WriterRun.Frame.bits, serializeWords_length]

def retag (w : ℕ) {u : ℕ} : {α : Type} → Program u α → Program w α
  | _, .done a => .done a
  | _, .compute f => .compute f
  | _, .thenDo p k => .thenDo (retag w p) (fun v => retag w (k v))
  | _, .scope f p => .scope (Frame.embed f w) (retag w p)

@[simp] theorem retag_value {u w : ℕ} {α : Type} (p : Program u α) :
    (retag w p).value = p.value := by
  induction p with
  | done _ | compute _ => rfl
  | thenDo _ _ hp hk => simp [retag, hp, hk, value_then]
  | scope _ _ ih => simp [retag, ih]

theorem retag_audit {u w : ℕ} {α : Type} (p : Program u α) (n : ℕ) :
    (retag w p).audit n = p.audit n := by
  induction p generalizing n with
  | done _ | compute _ => rfl
  | thenDo _ _ hp hk => simp only [retag, audit, hp, hk]
  | scope _ _ ih => simp only [retag, audit, Frame.embed_bits, ih]

theorem retag_within {u w : ℕ} {α : Type} {p : Program u α} {c : ℕ} (h : Within p c) :
    Within (retag w p) c := by
  intro n j hj
  rw [retag_audit] at hj
  exact h n j hj

end Grid.WriterRun.Program
