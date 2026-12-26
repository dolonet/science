import Grid.LBankInput

/-! Composition of the physical instructions, with an explicit
bound on temporary registers at every nesting depth. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

def Built (p : Expr) := ∀ {r b : ℕ} (e : Env b), b+space p ≤ r →
    ∃ code : Script r, Compiles p e code

theorem positive {w m : ℕ} {p : Expr} (h : allowance p m < 2^w) : 0 < w := by
  have hh := (allowance_base p m).trans_lt h
  by_contra he
  rw [show w = 0 by omega,pow_zero] at hh
  omega

theorem built_lit (n : ℕ) : Built (.lit n) := by
  intro r b e hr
  have hb : b < r := by unfold space at hr; omega
  refine ⟨install (reg b) n,fun s m w v _ h hv _ => ?_⟩
  have hf : n < 2^w := by simp only [allowance] at h; omega
  exact ⟨_,updates_fit hv _ _ hf,Same.write _ hb le_rfl _,by simp [Expr.eval],
    install_changes _ _ _ (reg b) n hf⟩

theorem built_copy (p : Expr) (f : ∀ {b}, Env b → ℕ)
    (h : ∀ {b} (e : Env b), f e < b)
    (k : ∀ {r b} (e : Env b) (s) (v : File r), Holds e s v → v (reg (f e)) = p.eval s) :
    Built p := by
  intro r b e hr
  have hb : b < r := by unfold space at hr; omega
  refine ⟨copyLimited (reg (f e)) (reg b),fun s m w v _ _ hv he => ?_⟩
  exact ⟨_,updates_fit hv _ _ (hv (reg (f e))),Same.write _ hb le_rfl _,by simpa using k e s v he,
    copy_changes _ _ _ (reg_ne ((h e).trans hb) hb (h e).ne)⟩

theorem built_slot (i : ℕ) : Built (.slot i) :=
  built_copy (.slot i) (fun e => e.slot i) (fun e => e.he i) (fun _ _ _ h => h.2.2 i)

theorem built_length : Built .length :=
  built_copy .length (fun e => e.size) (fun e => e.hs) (fun _ _ _ h => h.1)

theorem built_op (o : Op) {p q : Expr} (hp : Built p) (hq : Built q) :
    Built (.op o p q) := by
  intro r b e hr
  simp only [space,depth] at hr
  have hb : b < r := by omega
  obtain ⟨a,ha⟩ := hp (r:=r) e (by unfold space; omega)
  obtain ⟨c,hc⟩ := hq (r:=r) (e.raise (d:=b+1) (by omega)) (by unfold space; omega)
  obtain ⟨d,hd⟩ := operation (b:=b) o (show b+1 < r by omega) (by omega)
  refine ⟨a ≫ₛ c ≫ₛ d,fun s m w v hs h hv he => ?_⟩
  have hw := positive h
  have hf := (Grid.Register.RSpace.closed_run _ s m hs).1.trans_lt h
  simp only [Expr.eval] at hf
  simp only [allowance] at h
  have h0 := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt h
  simp only [need] at hs
  obtain ⟨z,hz,sz,oz,ez⟩ := ha s m w v (hs.slots (le_max_left ..)) (by omega) hv he
  obtain ⟨t,ht,st,ot,et⟩ := hc s m w z (hs.slots (le_max_right ..)) (by omega) hz
    ((he.same sz).raise _)
  have heq : t (reg b) = p.eval s := (st b (by omega)).trans oz
  obtain ⟨u,hu,su,ou,eu⟩ := hd (Tape.start s.input) w t hw ht hb (by rw [heq,ot]; exact hf)
  rw [heq,ot] at ou
  exact ⟨u,hu,(sz.trans (st.down (by omega))).trans su,ou,ez.seq (et.seq eu)⟩

end Grid.LBank
