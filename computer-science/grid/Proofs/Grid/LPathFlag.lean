import Grid.LPathBasic

/-! Boolean calls test exactly the value one. -/
namespace Grid.LPath
open Closed Closed.Register LBank
open Grid.Register (Expr Procedure)
open Grid.Register.RSpace
open BudgetRun
open Scan (Engine)
variable {r b : ℕ}
open Physical (ReaderStep combine)
variable {v u t : File r} {x y z tail : Stream} {e : Env b}

open Closed.Macro

def flag (c : Expr) := Expr.branch c (.lit 1) (.lit 0)

theorem flag_eq (c : Expr) (s : Grid.Register.Store) :
    (flag c).eval s = (c.test s).toNat := by
  by_cases h : c.eval s = 1 <;> simp [flag,Expr.eval,Expr.test,h]

theorem base (p : Expr) : Built (.base p) := by
  refine ⟨space (flag p),allowance (flag p),allowance_poly _,?_⟩
  intro r b e se hr
  obtain ⟨c,hc⟩ := LBank.compiler _ e hr
  refine ⟨.deterministic c,fun s m w v x tail hs h hv he _ _ => ?_⟩
  obtain ⟨u,hu,su,ou,eu⟩ := hc s m w v (hs.cut _) h hv he
  rw [flag_eq] at ou
  exact ⟨u,hu,⟨fun i hi _ => su i hi,by simpa [Procedure.eval,ReaderStep.bit] using su 1 se.room⟩,
    ou,.det eu⟩

def invert (b : ℕ) : LBank.Script r :=
  ifPred (reg b) (install (reg b) 0) (install (reg b) 1)

theorem invert_spec (src : Tape) {w : ℕ} (hw : 0 < w) (hb : b < r)
    (hv : Fits v w) {a : Bool} (ha : v (reg b) = a.toNat) :
    Writes (invert b) src w b v (!a).toNat := by
  have hh := (flag_lt_two (!a)).trans_le (below_pow w hw)
  refine ⟨_,updates_fit hv _ _ hh,Same.write _ hb le_rfl _,by simp,?_⟩
  apply branch_flag src w v hw _ a ha
  cases a <;> exact install_changes _ _ _ _ _ hh

theorem flip {p : Procedure .path} (hp : Built p) : Built (.flip p) := by
  obtain ⟨k,A,ha,hk⟩ := hp
  refine ⟨k+1,fun m => A m+1,bound_add ha (bound_const 1),?_⟩
  intro r b e se hr
  obtain ⟨c,hc⟩ := hk (r:=r) e se (by omega)
  refine ⟨.seq c (.deterministic (invert b)),fun s m w v x tail hs h hv he hx ht => ?_⟩
  dsimp only at h
  have hw : 0 < w := by by_contra hn; rw [show w = 0 by omega,pow_zero] at h; omega
  obtain ⟨u,hu,su,ou,eu⟩ := hc s m w v x tail hs (by omega) hv he hx ht
  obtain ⟨t,ht,st,ot,et⟩ := invert_spec (.start s.input) hw (by omega : b < r) hu ou
  exact ⟨t,ht,su.after st se.room,ot,.seq eu (.det et)⟩

end Grid.LPath
