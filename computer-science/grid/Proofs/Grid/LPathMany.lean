import Grid.LPathTrace

/-! Composition for all nested path programs. The bound is chosen
before seeing the instance, its witness or the width of the bank. -/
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
open Scan (Fold)

theorem many (f : Fold) (n : Expr) {p : Procedure .path} (hp : Built p) :
    Built (.many f n p) := by
  obtain ⟨k,A,ha,hk⟩ := hp
  refine ⟨space n+k+2,fun m => allowance n m + A (allowance n m),
    bound_add (allowance_poly n) (bound_comp ha (allowance_poly n)),?_⟩
  intro r b e se hr
  have hb : b+1 < r := by omega
  have hbb : b < r := by omega
  obtain ⟨c,hc⟩ := hk (r:=r) (extended e) se.extended (by omega)
  obtain ⟨N,hN⟩ := LBank.compiler n (r:=r) (e.raise (d:=b+1) (by omega)) (by omega)
  let a := ReaderStep.every f
  let i := reg (r:=r) (b+1)
  refine ⟨.seq (.deterministic (install (reg b) a.toNat)) (.seq (.deterministic N)
    (.seq (.deterministic (seekOne i)) (.seq (sweep f b c) (.deterministic (rewind (.work i)))))),
    fun s m w v x tail hs h hv he hx ht => ?_⟩
  dsimp only at h
  have hd : allowance n m < 2^w := by omega
  have hw := positive hd
  have hf := (flag_lt_two a).trans_le (below_pow w hw)
  let z := Function.update v (reg b) a.toNat
  have sz : Same b v z := Same.write _ hbb le_rfl _
  have hz : Fits z w := updates_fit hv _ _ hf
  obtain ⟨u,hu,su,ou,eu⟩ := hN s m w z (hs.cut _) hd hz ((he.same sz).raise _)
  have ss := sz.trans (su.down (by omega))
  have ho : u (reg b) = a.toNat := (su b (by omega)).trans (by simp [z])
  have hsame : u (budget r) = v (budget r) := ss 1 se.room
  rw [← hsame] at hx ht
  obtain ⟨t,hT,sT,oT,eT⟩ := sweep_trace se hc hs hw hb f n (by omega) _ le_rfl u hu
    (he.same ss) a ho ou x hx ht
  have hevery (l x : Bool) : combine l l x = x := by cases l <;> cases x <;> rfl
  change t (reg b) = (combine a a _).toNat at oT
  rw [hevery] at oT
  exact ⟨t,hT,sT.before ss se.room,oT,
    .seq (.det (install_changes _ _ v _ _ hf)) (.seq (.det eu)
      (.seq (.det (focus_eval (bank_AtWord ..))) (.seq eT
        (.det (Closed.Macro.restore_eval (bank_AtWord ..))))) )⟩

theorem built (paths : Paths) {a : Engine} (p : Procedure a) (h : a = .path) :
    Built (h ▸ p) := by
  induction p with
  | base p => subst h; exact base p
  | flip _ ih => subst h; exact flip (ih rfl)
  | fork b _ _ ih ik => subst h; exact fork b (ih rfl) (ik rfl)
  | branch c _ _ ih ik => subst h; exact branch c (ih rfl) (ik rfl)
  | many f n _ ih => subst h; exact many f n (ih rfl)
  | path n pad ruler cap a body accept => exact paths n pad ruler cap a body accept
  | image | vector => cases h

end Grid.LPath
