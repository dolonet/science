import Grid.RegisterSyntax

/-! Renaming of registers is a static operation on finite syntax.
Bound loop registers retain their original two addresses. -/
namespace Grid.Register
variable {ι κ : Type}

def extend (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => r i + 1

def Expr.rename (r : ℕ → ℕ) : Expr → Expr
  | .lit v => .lit v
  | .slot i => .slot (r i)
  | .length => .length
  | .input p => .input (p.rename r)
  | .peek p => .peek (p.rename r)
  | .digits p => .digits (p.rename r)
  | .op a p q => .op a (p.rename r) (q.rename r)
  | .branch c p q => .branch (c.rename r) (p.rename r) (q.rename r)
  | .loop n b a p => .loop (n.rename r) (b.rename r) (a.rename r)
      (p.rename (extend (extend r)))

structure Aligned (r : ℕ → ℕ) (s t : Store) : Prop where
  input : t.input = s.input
  vector : t.vector = s.vector
  slot : ∀ i, t.slot (r i) = s.slot i

theorem Aligned.push {r : ℕ → ℕ} {s t : Store} (h : Aligned r s t) (v : ℕ) :
    Aligned (extend r) (s.push v) (t.push v) := by
  refine ⟨h.input,h.vector,?_⟩
  rintro (_|j)
  · rfl
  · exact h.slot j

theorem Expr.rename_eq (p : Expr) {r : ℕ → ℕ} {s t : Store} (h : Aligned r s t) :
    (p.rename r).eval t = p.eval s := by
  induction p generalizing s t r with
  | lit => rfl
  | slot i => exact h.slot i
  | length => exact congrArg List.length h.input
  | input p ih => simp only [rename,eval,h.input,ih h]
  | peek p ih => simp only [rename,eval,h.vector,ih h]
  | digits p ih => simp only [rename,eval,ih h]
  | op a p q hp hq => simp only [rename,eval,hp h,hq h]
  | branch a p q ha hp hq => simp only [rename,eval,ha h,hp h,hq h]
  | loop n b a p hn hb ha hp =>
    have H (i z : ℕ) := hp ((h.push i).push z)
    simp only [rename,eval,hn h,hb h,ha h,H]

end Grid.Register
