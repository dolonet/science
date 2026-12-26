import Grid.LBankBuild

/-! Unary operations include two different input ports. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

open Grid.Register.RSpace (Unary unaryExpr closed_run)

def unary (e : Env b) : Unary → Script r
  | .input => inputAt b
  | .peek => peek b e.packet
  | .digits => countDigits b

theorem built_unary (o : Unary) {p : Expr} (hp : Built p) : Built (unaryExpr o p) := by
  intro r b e hr
  have hd : depth (unaryExpr o p) = depth p+1 := by cases o <;> rfl
  simp only [space,hd] at hr
  have hb : b+2 < r := by omega
  obtain ⟨a,ha⟩ := hp (r:=r) e (by unfold space; omega)
  refine ⟨a ≫ₛ unary e o,fun s m w v hs h hv he => ?_⟩
  have hsize := (closed_run _ s m hs).1.trans_lt h
  have hw := positive h
  rw [show allowance (unaryExpr o p) m = allowance p m+2 by cases o <;> rfl] at h
  rw [show need (unaryExpr o p) = need p by cases o <;> rfl] at hs
  obtain ⟨z,hz,sz,oz,ez⟩ := ha s m w v hs (by omega) hv he
  have h2 : 2 < 2^w := by omega
  have hw' : Writes (unary e o) (Tape.start s.input) w b z ((unaryExpr o p).eval s) := by
    cases o with
    | input =>
      simpa only [unary,unaryExpr,Expr.eval,oz] using input_spec s.input hw (show b < r by omega) z hz
    | peek =>
      have hpk := (he.same sz).2.1
      simpa only [unary,unaryExpr,Expr.eval,oz] using peek_spec (Tape.start s.input) h2 hb z hz e.hp _ hpk
    | digits =>
      simp only [unaryExpr,Expr.eval,CircuitRun.binarySize_spec] at hsize ⊢
      simpa only [oz] using count_spec (Tape.start s.input) h2 hb z hz (by rw [oz]; exact hsize)
  obtain ⟨u,hu,su,ou,eu⟩ := hw'
  exact ⟨u,hu,sz.trans su,ou,ez.seq eu⟩

end Grid.LBank
