import Grid.LPathFork

/-! A conditional consumes bits only in the selected branch. -/
namespace Grid.LPath
open Closed Closed.Register LBank
open Grid.Register (Expr Procedure)
open Grid.Register.RSpace
open BudgetRun
open Scan (Engine)
variable {r b : ℕ}
open Physical (ReaderStep combine)
variable {v u t : File r} {x y z tail : Stream} {e : Env b}

theorem branch (c : Expr) {p q : Procedure .path} (hp : Built p) (hq : Built q) :
    Built (.branch c p q) := by
  obtain ⟨k,A,ha,hk⟩ := hp
  obtain ⟨l,B,hb,hl⟩ := hq
  let d := flag c
  refine ⟨k+l+space d,fun m => A m+B m+allowance d m,
    bound_add (bound_add ha hb) (allowance_poly d),?_⟩
  intro r b e se hr
  obtain ⟨f,hf⟩ := hk (r:=r) e se (by omega)
  obtain ⟨g,hg⟩ := hl (r:=r) e se (by omega)
  obtain ⟨z,hz⟩ := LBank.compiler d (r:=r) e (by omega)
  refine ⟨.seq (.deterministic z) (.branch (.bit (.work (reg b))) f g),
    fun s m w v x tail hs h hv he hx ht => ?_⟩
  dsimp only at h
  have hd : allowance d m < 2^w := by omega
  obtain ⟨u,hu,su,ou,eu⟩ := hz s m w v (hs.cut _) hd hv he
  rw [show d.eval s = _ from flag_eq c s] at ou
  have hbit := flag_bit (.start s.input) w u (reg b) (c.test s) (positive hd) ou
  have hsame : u (budget r) = v (budget r) := su 1 se.room
  rw [← hsame] at hx ht
  simp only [Procedure.eval]
  split <;> rename_i hh
  · obtain ⟨t,htt,st,ot,et⟩ := hf s m w u x tail hs (by omega) hu (he.same su) hx ht
    exact ⟨t,htt,st.before su se.room,ot,.seq (.det eu) (.yes (hbit.trans hh) et)⟩
  · obtain ⟨t,htt,st,ot,et⟩ := hg s m w u x tail hs (by omega) hu (he.same su) hx ht
    exact ⟨t,htt,st.before su se.room,ot,
      .seq (.det eu) (.no (hbit.trans (Bool.eq_false_iff.mpr hh)) et)⟩

end Grid.LPath
