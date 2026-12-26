import Grid.LPathFlag

/-! A fork threads the actual unread suffix into the second arm.
Combining two Boolean registers overwrites just the first register. -/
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

def merge (b j : ℕ) (both : Bool) : LBank.Script r :=
  if both then ifPred (reg j) .skip (install (reg b) 0)
    else ifPred (reg j) (install (reg b) 1) .skip

theorem merge_spec (src : Tape) {w j : ℕ} (both : Bool) (hw : 0 < w)
    {a c : Bool} (ha : v (reg b) = a.toNat) (hc : v (reg j) = c.toNat) :
    Changes (merge b j both) src w v [] (Function.update v (reg b) (combine both a c).toNat) := by
  have hh : Function.update v (reg b) a.toNat = v := by rw [← ha,Function.update_eq_self]
  cases both <;> apply branch_flag src w v hw _ c hc
  · cases c
    · simp [combine,hh]; exact .skip _
    · simpa [combine] using install_changes src w v (reg b) 1 (below_pow w hw)
  · cases c
    · simpa [combine] using install_changes src w v (reg b) 0 (Nat.two_pow_pos w)
    · simp [combine,hh]; exact .skip _

theorem fork (both : Bool) {p q : Procedure .path} (hp : Built p) (hq : Built q) :
    Built (.fork both p q) := by
  obtain ⟨k,A,ha,hk⟩ := hp
  obtain ⟨l,B,hb,hl⟩ := hq
  refine ⟨k+l+1,fun m => A m+B m+1,bound_add (bound_add ha hb) (bound_const 1),?_⟩
  intro r b e se hr
  have hd : b ≤ b+1 := by omega
  obtain ⟨c,hc⟩ := hk (r:=r) e se (by omega)
  obtain ⟨d,hd'⟩ := hl (r:=r) (e.raise hd) (se.raise hd) (by omega)
  refine ⟨.seq c (.seq d (.deterministic (merge b (b+1) both))),
    fun s m w v x tail hs h hv he hx ht => ?_⟩
  dsimp only at h
  have hw : 0 < w := by by_contra hn; rw [show w = 0 by omega,pow_zero] at h; omega
  obtain ⟨u,hu,su,ou,eu⟩ := hc s m w v x tail hs (by omega) hv he hx ht
  obtain ⟨hy,ht'⟩ := su.next hx ht suffix_length
  obtain ⟨t,hu',st,ot,et⟩ := hd' s m w u (p.eval s x).2 tail hs (by omega) hu
    ((su.1.holds se he).raise hd) hy ht'
  have st' := su.trans (st.down hd) suffix_length suffix_length
  have ho := (st.1 b (by omega) se.room.ne').trans ou
  have hf := (flag_lt_two (combine both (p.eval s x).1 (q.eval s (p.eval s x).2).1)).trans_le
    (below_pow w hw)
  exact ⟨_,updates_fit hu' (reg b) _ hf,
    st'.after (Same.write _ (by omega : b < r) le_rfl _) se.room,
    Function.update_same ..,.seq eu (.seq et (.det (merge_spec _ both hw ho ot)))⟩

end Grid.LPath
