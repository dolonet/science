import Grid.LBankAdvance

/-! The invariant identifies the counter and the accumulator at entry
to every iteration. It covers the zero-iteration case without clipping. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

def bodyStep (b : ℕ) (p : Script r) : Script r :=
  p ≫ₛ extreme (b+4) (b+1) ≫ₛ advanceLoop b

open Grid.Register (iterate)

theorem loop_trace {e : Env b} {p : Expr} {c : Script r} (hc : Compiles p (inside e) c)
    {s : Grid.Register.Store} {m w : ℕ} (hb : b+4 < r)
    (hs : Small s (need p-2) m) (hp : allowance p m < 2^w)
    (cap : ℕ) (f : ℕ → ℕ)
    (step : ∀ i, f (i+1) = min (p.eval ((s.push i).push (f i))) cap)
    (bound : ∀ i, f i ≤ m) (n i : ℕ) (hn : i+n ≤ m)
    (v : File r) (hv : Fits v w) (he : Holds e s v)
    (h0 : v (reg b) = n) (h1 : v (reg (b+1)) = cap)
    (h2 : v (reg (b+2)) = f i) (h3 : v (reg (b+3)) = i) :
    ∃ z : File r, Fits z w ∧ Same b v z ∧ z (reg (b+2)) = f (i+n) ∧
      Iterations (reg b) (bodyStep b c) (bank (.start s.input) w v) [] (bank (.start s.input) w z) := by
  induction n generalizing i v with
  | zero =>
    exact ⟨v,hv,Same.refl _ _,h2,.stop (bank_AtWord ..) (by rw [digits_value _ _ (hv _),h0])⟩
  | succ n ih =>
    let t := (s.push i).push (f i)
    have ht : Small t (need p) m :=
      ((hs.push (by omega : i ≤ m)).push (bound i)).slots (by omega)
    have hm := (allowance_base p m).trans_lt hp
    obtain ⟨u,hu,su,ou,eu⟩ := hc t m w v ht hp hv (he.inside h3 h2)
    have hh := min_spec (b:=b+4) (show b+1 < r by omega) (by omega)
    obtain ⟨a,ha,sa,oa,ea⟩ := hh (Tape.start s.input) w u (positive hp) hu hb
      ((min_le_left ..).trans_lt (hu _))
    rw [ou,su _ (by omega),h1] at oa
    have of' : a (reg (b+4)) = f (i+1) := oa.trans (step i).symm
    have keep := su.trans sa
    have hi : a (reg (b+3)) = i := (keep _ (by omega)).trans h3
    obtain ⟨y,hy,sy,y0,y1,y2,y3,ey⟩ :=
      advance_spec (Tape.start s.input) hb a ha (by omega)
    have sy' := (keep.down (by omega : b ≤ b+4)).trans sy
    rw [keep _ (by omega),h0,Nat.add_sub_cancel] at y0
    rw [keep _ (by omega),h1] at y1
    rw [of'] at y2
    rw [hi] at y3
    obtain ⟨z,hz,sz,oz,ez⟩ := ih (i+1) (by omega) y hy (he.same sy') y0 y1 y2 y3
    exact ⟨z,hz,sy'.trans sz,by rwa [show i+(n+1) = i+1+n by omega],
      .step (bank_AtWord ..) (by rw [digits_value _ _ (hv _),h0]; omega)
        (eu.seq (ea.seq ey)) ez⟩

end Grid.LBank
