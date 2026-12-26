import Grid.RouterTable
import Grid.RouterClauses

/-! Running the two fixed programs on complete layout blocks. The word
instruction count includes one input fetch and one output write per port,
also when the bit is a constant. The header length is included separately. -/
namespace Grid.Routing
open Grid.Complexity Grid.Complexity.Projection ThreeSAT Expr Finset

def output (program : Expr) (x : Input) (data : ℕ → Bool) :=
  let z := eval x program
  if z < 2 then decide (z = 1) else data (z - 2)

def work {J : Type} [Fintype J] (program : Expr) (x : J → Input) :=
  ∑ p, (steps (x p) program + 2)

theorem work_bound {J : Type} [Fintype J] (e : Expr) (x : J → Input) :
    work e x ≤ (size e+2) * Fintype.card J := by
  have h := sum_le_card_nsmul univ (fun j => steps (x j) e + 2) (size e+2)
    (fun j _ => Nat.add_le_add_right (steps_le _ _) 2)
  simpa only [work,nsmul_eq_mul,card_univ,mul_comm] using h

theorem total_bound {J : Type} [Fintype J] (e : Expr) (x : J → Input)
    (header L : ℕ) (h : header + Fintype.card J ≤ L) :
    header + work e x ≤ (size e + 2) * L := by
  have hh : header ≤ (size e+2)*header := Nat.le_mul_of_pos_left _ (by omega)
  apply (Nat.add_le_add hh (work_bound e x)).trans
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ h

theorem clause_bits (s : Shape) (F : Form s) (data : ℕ → Bool)
    (h : ∀ i, data (addr s i) = incidences s F i) (p : Port (expand s)) :
    output Clause.program (Clause.feed s p) data = incidences _ (emit s F) p := by
  rw [clause_realizes,output,Clause.correct]
  exact read_encoded _ _ _ h _

theorem table_bits (s : Shape) (x : TableData s) (data : ℕ → Bool)
    (h : ∀ i, data (Table.address s i) = tableBits s x i) (p : TablePort (enlarge s)) :
    output Table.program (Table.feed s p) data = tableBits _ (insertBits s x) p := by
  rw [table_realizes,output,Table.correct]
  exact read_encoded _ _ _ h _

theorem clause_work (s : Shape) :
    (expand s).1 + (expand s).2 + 1 + work Clause.program (Clause.feed s) ≤
      (size Clause.program + 2) * (80 * span unsat s ^ 2) :=
  total_bound _ _ _ _ (gadget_bound none s)

theorem table_work (s : Shape) :
    (enlarge s).1 + (enlarge s).2 + 1 + work Table.program (Table.feed s) ≤
      (size Table.program + 2) * (4 * span minimum s) :=
  total_bound _ _ _ _ (table_bound false s)

theorem clause_registers (s : Shape) (p : Port (expand s)) (r : Reg) :
    r.get (Clause.feed s p) < 8 * span unsat s := by
  have h : s.1+s.2+1 ≤ span unsat s := Nat.le_add_right ..
  have he : p.1.val < s.1+3*s.2+4 := p.1.isLt
  have hv : p.2.2.1.val < s.1+s.2+3 := p.2.2.1.isLt
  have := slot_lt p.2.1
  have := flag_lt p.2.2.2
  cases r <;> simp only [Reg.get,Clause.feed] <;> omega

theorem table_registers (s : Shape) (p : TablePort (enlarge s)) (r : Reg) :
    r.get (Table.feed s p) < 8 * span minimum s := by
  have he := Table.address_lt (enlarge s) p
  simp only [enlarge,pow_add] at he
  rw [minimum,table_size]
  cases r <;> simp only [Reg.get,Table.feed,enlarge] <;> omega

/-- Each intermediate register in either fixed expression is polynomially
bounded, by applying this lemma also to each subexpression. -/
theorem clause_values (s : Shape) (p : Port (expand s)) (e : Expr) :
    eval (Clause.feed s p) e + 1 ≤ (8 * span unsat s)^size e :=
  value_le (by unfold span; omega) (clause_registers s p) e

theorem table_values (s : Shape) (p : TablePort (enlarge s)) (e : Expr) :
    eval (Table.feed s p) e + 1 ≤ (8 * span minimum s)^size e :=
  value_le (by unfold span; omega) (table_registers s p) e

end Grid.Routing
