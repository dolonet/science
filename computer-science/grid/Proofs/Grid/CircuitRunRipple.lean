import Grid.CircuitRunTrace

/-! Digit-level simulation of the ripple pass used by the executable
bounded addition and subtraction. The state models the two suffixes
and the written work word; the originals can be retained by the caller. -/
namespace Grid.CircuitRun
open Grid.CircuitTape

structure RippleState where
  left : List Bool
  right : List Bool
  written : List Bool
  carry : Bool

def RippleState.step (u : RippleState) : Option RippleState :=
  match u.left,u.right with
  | a :: as, b :: bs =>
    let sum := a.toNat + b.toNat + u.carry.toNat
    some ⟨as,bs,decide (sum % 2 = 1) :: u.written,decide (2 ≤ sum)⟩
  | _, _ => none

def RippleState.output (u : RippleState) : List Bool × Bool :=
  ripplePut (fun dst bit => bit :: dst) u.left u.right u.carry u.written

theorem RippleState.step_output {u v : RippleState} (h : u.step = some v) :
    u.output = v.output := by
  obtain ⟨l,r,s,c⟩ := u
  cases l <;> cases r <;> simp only [step, Option.some.injEq] at h
  cases h
  rfl

theorem RippleState.step_width {u v : RippleState} (h : u.step = some v) :
    v.left.length + v.written.length = u.left.length + u.written.length ∧
    v.right.length + v.written.length = u.right.length + u.written.length := by
  obtain ⟨l,r,s,c⟩ := u
  cases l <;> cases r <;> simp only [step, Option.some.injEq] at h
  cases h
  simp only [List.length_cons]
  omega

def rippleStart {w : ℕ} (a b : Word w) (c : Bool) : RippleState := ⟨a.val,b.val,[],c⟩

inductive RippleReached (start : RippleState) : RippleState → Prop
  | first : RippleReached start start
  | next {u v} : RippleReached start u → u.step = some v → RippleReached start v

theorem ripple_live {w : ℕ} (a b : Word w) (c : Bool) (u : RippleState)
    (h : RippleReached (rippleStart a b c) u) :
    u.left.length + u.written.length = w ∧
    u.right.length + u.written.length = w ∧
    u.left.length + u.right.length + u.written.length + 1 ≤ 2*w+1 ∧
    u.output.1.reverse = (rippleWord a b c).1.val ∧ u.output.2 = (rippleWord a b c).2 := by
  induction h with
  | first =>
    simp only [rippleStart, List.length_nil, Nat.add_zero, a.property,b.property]
    refine ⟨trivial,trivial,by omega,rfl,rfl⟩
  | next _ h ih =>
    obtain ⟨hl,hr⟩ := RippleState.step_width h
    obtain ⟨ha,hb,_,hc,hd⟩ := ih
    rw [← RippleState.step_output h]
    exact ⟨hl.trans ha,hr.trans hb,by omega,hc,hd⟩

end Grid.CircuitRun
