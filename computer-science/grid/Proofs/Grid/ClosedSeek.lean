import Grid.ClosedFrameSemantics

/-! Read-only input seeking with an actual, finite binary countdown.
The search saturates at the right marker without allocating input cells. -/
namespace Grid.Closed
open Code Macro Register CircuitTape

namespace Tape

def walkRight : ℕ → Tape → Tape
  | 0,t => t
  | n+1,t => walkRight n t.rightStep

theorem walkRight_layout (n : ℕ) (a b : List Bool) :
    walkRight n ⟨a,b⟩ = ⟨(b.take n).reverse++a,b.drop n⟩ := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    cases b with
    | nil => simpa [walkRight,rightStep] using ih a []
    | cons h t =>
      simpa only [walkRight,rightStep,List.take_succ_cons,List.drop_succ_cons,List.reverse_cons,
        List.append_assoc,List.singleton_append] using ih (h::a) t

theorem walkRight_start (n : ℕ) (xs : List Bool) :
    (walkRight n (start xs)).right.head? = xs.get? n := by
  rw [start,walkRight_layout]
  change (xs.drop n).head? = _
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x t => exact ih t

theorem walkRight_size (n : ℕ) (t : Tape) : (walkRight n t).size = t.size := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [walkRight,ih,right_size]

end Tape

namespace Register

theorem move_input (d : Side) (t : Tape) (w : ℕ) (v : Values r) :
    Eval (move .input d) (bank t w v) [] (bank (d.move t) w v) := move_eval (bank t w v) .input d

private theorem seek_iterations (t : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) (i : Fin r) :
    Iterations i (move .input .right ≫ₛ decrement i) (bank t w v) []
      (bank (Tape.walkRight (v i) t) w (Function.update v i 0)) := by
  generalize he : v i = n
  induction n generalizing t v with
  | zero =>
    have hb : Function.update v i 0 = v := by rw [← he,Function.update_eq_self]
    rw [hb]
    exact .stop (bank_AtWord ..) (by rwa [digits_value _ _ (hv i)])
  | succ n ih =>
    let u := Function.update v i (v i-1)
    have hu : Fits u w := updates_fit hv i _ ((Nat.sub_le ..).trans_lt (hv i))
    have hu' : u i = n := by simp [u,he]
    have hfin : Function.update u i 0 = Function.update v i 0 := Function.update_idem ..
    have hb := move_input .right t w v
    have hc := dec_changes t.rightStep w v hv i
    have hn := ih t.rightStep u hu hu'
    rw [hfin] at hn
    exact .step (bank_AtWord ..) (by rw [digits_value _ _ (hv i),he]; omega) (hb.seq hc) hn

theorem seekInputBy_eval (t : Tape) (w : ℕ) (v : Values r) (hv : Fits v w)
    {src scratch : Fin r} (h : src ≠ scratch) :
    Eval (seekInputBy src scratch) (bank t w v) []
      (bank (Tape.walkRight (v src) (Tape.start t.bits)) w (Function.update v scratch 0)) := by
  let u := Function.update v scratch (v src)
  have he := rewind_eval (bank t w v) (Head.input : Head r)
  have hc := copy_changes (Tape.start t.bits) w v h
  have hw := (seek_iterations (Tape.start t.bits) w u (updates_fit hv scratch _ (hv src)) scratch).eval
  have hu : u scratch = v src := by simp [u]
  have hz : Function.update u scratch 0 = Function.update v scratch 0 := Function.update_idem ..
  rw [hu,hz] at hw
  exact he.seq (hc.seq hw)

end Register
end Grid.Closed
