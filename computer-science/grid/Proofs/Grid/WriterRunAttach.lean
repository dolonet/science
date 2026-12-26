import Grid.WriterRunProgram

/-! Lift a proven result invariant through the same instruction stream.
The proof is erased. In particular a returned dynamic word is certified
without comparing it with a recomputation of its specification. -/
namespace Grid.WriterRun.Program

instance {w : ℕ} : Monad (Program w) where
  pure := .done
  bind := Program.thenDo

@[simp] theorem value_pure {w : ℕ} {α : Type} (a : α) :
    (pure a : Program w α).value = a := rfl

@[simp] theorem value_bind {w : ℕ} {α β : Type} (p : Program w α) (k : α → Program w β) :
    (p >>= k).value = (k p.value).value := rfl

def attach {w : ℕ} : {α : Type} → (p : Program w α) →
    (P : α → Prop) → P p.value → Program w {a // P a}
  | _, .done a, _, h => .done ⟨a,h⟩
  | _, .compute f, _, h => .compute (fun u => ⟨f u,by cases u; exact h⟩)
  | _, .scope f p, P, h => .scope f (attach p P h)
  | _, .thenDo p k, P, h => .thenDo (attach p (fun a => P (k a).value) h)
      (fun a => attach (k a.val) P a.property)

@[simp] theorem attach_value {w : ℕ} {α : Type} (p : Program w α) (P : α → Prop) (h : P p.value) :
    ((attach p P h).value).val = p.value := by
  induction p with
  | done _ | compute _ => rfl
  | scope _ _ ih => exact ih _ _
  | thenDo p k hp hk =>
    simp only [attach,value_then,hk,hp]

@[simp] theorem attach_audit {w : ℕ} {α : Type} (p : Program w α) (P : α → Prop) (h : P p.value)
    (n : ℕ) : ((attach p P h).audit n).2 = (p.audit n).2 := by
  induction p generalizing n with
  | done _ | compute _ => rfl
  | scope _ _ ih => exact ih _ _ _
  | thenDo p k hp hk =>
    simp only [attach,audit,hp,hk]
    have he : (((attach p (fun a => P (k a).value) h).audit n).1).val = (audit p n).1 := by
      rw [audit_value,audit_value,attach_value]
    rw [he]

theorem attach_within {w : ℕ} {α : Type} (p : Program w α) (P : α → Prop) (h : P p.value)
    {c : ℕ} (hc : Within p c) : Within (attach p P h) c := by
  intro n j hj
  rw [attach_audit] at hj
  exact hc n j hj

end Grid.WriterRun.Program
