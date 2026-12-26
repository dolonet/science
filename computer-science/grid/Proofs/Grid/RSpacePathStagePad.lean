import Grid.RSpacePathStageMath

/-! Padding uses the same bounded packet reader, while preserving the
final scan accumulator. The discarded suffix follows list-drop semantics. -/
namespace Grid.LPath
open Closed Closed.Register Closed.Macro LBank
open Grid.Register.RSpace
variable {r b : ℕ}

def PadInv (e : Env b) (s : Grid.Register.Store) (width : ℕ) (j a : ℕ) (v : File r) : Prop :=
  Holds e s v ∧ v (reg (b+2)) = j ∧ v (reg (b+3)) = width ∧ v (reg (b+5)) = a

def padStep (width a : ℕ) (x : Stream) : ℕ × Stream := (a,x.drop width)

def discard (hb : 1 < b) (hr : b+11 ≤ r) : Prog r :=
  .seq (pullPacket hb hr) (.deterministic (decrement (reg (b+2))))

theorem discard_exact {e : Env b} (se : Safe e) (hr : b+11 ≤ r)
    (s : Grid.Register.Store) (w width j a : ℕ) (v : File r) (x tail : Stream)
    (hpow : 2^width < 2^w) (hpos : 0 < w) (hR : PadInv e s width (j+1) a v)
    (hv : Fits v w) (hx : x.length ≤ v (budget r)) (htail : tail = [] ∨ x.length = v (budget r)) :
    ∃ u : File r, Fits u w ∧ PadInv e s width j a u ∧ Effects b v u x (x.drop width) ∧
      Choice.Eval (discard se.room hr) (bank (.start s.input) w v) (x++tail)
        (bank (.start s.input) w u) (x.drop width++tail) := by
  obtain ⟨he,hj,hd,ha⟩ := hR
  let src := Tape.start s.input
  have hb := se.room
  obtain ⟨t,htt,st,_,_,et⟩ := pullPacket_exact hb hr src w v x tail hv (below_pow _ hpos)
    (hv _) (by rwa [hd]) hx htail
  rw [hd] at st et
  let i := reg (r:=r) (b+2)
  let u := Function.update t i (t i-1)
  have hu : Fits u w := updates_fit htt _ _ ((Nat.sub_le ..).trans_lt (htt _))
  have su : Same b t u := Same.write _ (by omega) (by omega) _
  have es : Effects b v u x (x.drop width) := (st.down (by omega)).after su hb
  have hcount : u i = j := by simp [u,i,st.1 (b+2) (by omega) (by omega),hj]
  have hwidth : u (reg (b+3)) = width := by
    simp [u,i,reg_ne (show b+3 < r by omega) (show b+2 < r by omega) (by omega),st.1 (b+3) (by omega) (by omega),hd]
  have hacc : u (reg (b+5)) = a := by
    simp [u,i,reg_ne (show b+5 < r by omega) (show b+2 < r by omega) (by omega),st.1 (b+5) (by omega) (by omega),ha]
  exact ⟨u,hu,⟨es.1.holds se he,hcount,hwidth,hacc⟩,es,.seq et (.det (dec_changes src w t htt i))⟩

end Grid.LPath
