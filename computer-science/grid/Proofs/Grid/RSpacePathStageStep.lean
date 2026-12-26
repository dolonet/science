import Grid.RSpacePathStageMath

/-! A scan round reads a packet, evaluates the transition on the
augmented environment, clamps its value, and decrements the round count. -/
namespace Grid.LPath
open Closed Closed.Code Closed.Register Closed.Macro LBank
open Grid.Register (Expr Store packet scan)
open Grid.Register.RSpace
variable {r b : ℕ}

def advance (b : ℕ) (body : LBank.Script r) : LBank.Script r :=
  body ≫ₛ extreme (b+11) (b+4) ≫ₛ copyLimited (reg (b+11)) (reg (b+5)) ≫ₛ decrement (reg (b+1))

def scanStep (s : Store) (p : Expr) (width cap a : ℕ) (x : Stream) : ℕ × Stream :=
  (min cap (p.eval (packet s a (x.take width))),x.drop width)

def RoundInv (e : Env b) (s : Store) (m width cap padding : ℕ) (j a : ℕ) (v : File r) : Prop :=
  Holds e s v ∧ v (reg (b+1)) = j ∧ v (reg (b+2)) = padding ∧
    v (reg (b+3)) = width ∧ v (reg (b+4)) = cap ∧ v (reg (b+5)) = a ∧ a ≤ m

theorem advance_exact {e : Env b} (se : Safe e) (hr : b+11 < r)
    {p : Expr} {code : LBank.Script r} (hc : Compiles p (packetEnv e) code)
    (s : Store) (m M w width cap padding j a : ℕ) (v : File r) (x tail : Stream)
    (hs : SmallAll s m) (hm : m ≤ M) (hcap : cap ≤ M)
    (hwidth : width ≤ M) (hpow : 2^width < 2^w) (hpos : 0 < w)
    (hbody : allowance p M < 2^w) (hR : RoundInv e s M width cap padding (j+1) a v)
    (hv : Fits v w) (hx : x.length ≤ v (budget r)) (htail : tail = [] ∨ x.length = v (budget r)) :
    let y := scanStep s p width cap a x
    ∃ u : File r, Fits u w ∧ RoundInv e s M width cap padding j y.1 u ∧
      Effects b v u x y.2 ∧
      Choice.Eval (.seq (pullPacket se.room hr.le) (.deterministic (advance b code)))
        (bank (.start s.input) w v) (x++tail) (bank (.start s.input) w u) (y.2++tail) := by
  obtain ⟨he,hj,hpad,hd,hc',ha,hM⟩ := hR
  let src := Tape.start s.input
  have hb := se.room
  obtain ⟨t,htt,st,oc,ol,et⟩ := pullPacket_exact hb hr.le src w v x tail hv (below_pow _ hpos)
    (hv _) (by rwa [hd]) hx htail
  rw [hd] at st oc ol et
  let s' := packet s a (x.take width)
  have hsmall : SmallAll s' M := small_packet hs hm hM ((List.length_take_le _ _).trans hwidth)
  have hpkt : Holds (packetEnv e) s' t :=
    holds_packet ((st.down (by omega)).1.holds se he)
      ((st.1 (b+5) (by omega) (by omega)).trans ha) oc ol
  obtain ⟨f,hf,sf,of,ef⟩ := hc s' M w t (hsmall.cut _) hbody htt hpkt
  have hq : min (f (reg (b+11))) (f (reg (b+4))) < 2^w := (min_le_left ..).trans_lt (hf _)
  obtain ⟨g,hg,sg,og,eg⟩ := min_spec (r:=r) (b:=b+11) (j:=b+4) (by omega) (by omega)
    src w f hpos hf hr hq
  have sfg := sf.trans sg
  have hout : g (reg (b+11)) = min cap (p.eval s') := by
    rw [og,of,sf (b+4) (by omega),st.1 (b+4) (by omega) (by omega),hc',min_comm]
  let u₀ := Function.update g (reg (b+5)) (g (reg (b+11)))
  have hu₀ : Fits u₀ w := updates_fit hg _ _ (hg _)
  have su₀ : Same (b+5) g u₀ := Same.write _ (by omega) le_rfl _
  let u := Function.update u₀ (reg (b+1)) (u₀ (reg (b+1))-1)
  have hu : Fits u w := updates_fit hu₀ _ _ ((Nat.sub_le ..).trans_lt (hu₀ _))
  have su : Same (b+1) u₀ u := Same.write _ (by omega) le_rfl _
  have H (k : ℕ) (hk : k < b+5) (h1 : k ≠ 1) (hk1 : k ≠ b+1) : u (reg k) = v (reg k) := by
    have hn : reg (r:=r) k ≠ reg (b+1) := reg_ne (by omega) (by omega) hk1
    have h := (su₀ k hk).trans ((sfg k (by omega)).trans (st.1 k (by omega) h1))
    simpa [u,hn] using h
  have hcount : u (reg (b+1)) = j := by
    simp [u,su₀ (b+1) (by omega),sfg (b+1) (by omega),st.1 (b+1) (by omega) (by omega),hj]
  have hacc : u (reg (b+5)) = min cap (p.eval s') := by
    simp [u,u₀,reg_ne (show b+5 < r by omega) (show b+1 < r by omega) (by omega),hout]
  have effects : Effects b v u x (x.drop width) :=
    Effects.after ((st.down (by omega)).after ((sfg.down (by omega)).trans (su₀.down (by omega))) hb)
      (su.down (by omega)) hb
  exact ⟨u,hu,⟨effects.1.holds se he,hcount,(H (b+2) (by omega) (by omega) (by omega)).trans hpad,
      (H (b+3) (by omega) (by omega) (by omega)).trans hd,
      (H (b+4) (by omega) (by omega) (by omega)).trans hc',hacc,(min_le_left ..).trans hcap⟩,
    effects,.seq et (.det (ef.seq (eg.seq ((copy_changes src w g
      (reg_ne (show b+11 < r by omega) (show b+5 < r by omega) (by omega))).seq
        (dec_changes src w u₀ hu₀ _)))))⟩

end Grid.LPath
