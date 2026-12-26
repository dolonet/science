import Grid.WriterRunProgram

/-! Digit-level passes used by the shared writer. A suffix and its
already written prefix are work regions. The next tail call reuses these
regions. In particular a ripple step is the existing bit transition. -/
namespace Grid.WriterRun.Digits
open Grid.CircuitRun Grid.CircuitTape Program

def reverseStep {w : ℕ} : List Bool → List Bool → Program w (List Bool)
  | [], built => .scope (bank [] built) (.done built)
  | b::tail, built => .thenDo (atomic (bank [] (b::tail ++ built)) (fun _ => b::built))
      (reverseStep tail)

theorem reverseStep_value {w : ℕ} (a b : List Bool) :
    (@reverseStep w a b).value = a.reverse ++ b := by
  induction a generalizing b with
  | nil => rfl
  | cons a t ih =>
    simp only [reverseStep, value_then, value_atomic, ih, List.reverse_cons,
      List.append_assoc, List.singleton_append]

theorem reverseStep_within {w : ℕ} (a b : List Bool) :
    Within (@reverseStep w a b) (a.length+b.length) := by
  induction a generalizing b with
  | nil =>
    simpa [reverseStep, bank_bits] using
      scope_within (bank (w:=w) [] b) (done_within (w:=w) b)
  | cons a t ih =>
    rw [reverseStep]
    apply then_within
    · simpa [bank_bits, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        atomic_within (bank (w:=w) [] (a::t ++ b)) (fun _ => a::b)
    · simp only [value_atomic]
      exact widen (ih _) (by simp only [List.length_cons]; omega)

def rippleFrame {w : ℕ} (u : RippleState) : Frame w :=
  bank [] (u.carry :: u.left ++ u.right ++ u.written)

def terminal {w : ℕ} (u : RippleState) : Program w (List Bool × Bool) :=
  .scope (bank [] [u.carry]) (.thenDo (reverseStep u.written []) (fun v => .done (v,u.carry)))

def rippleLoop {w : ℕ} : ℕ → RippleState → Program w (List Bool × Bool)
  | 0,u => terminal u
  | j+1,u => .thenDo (atomic (rippleFrame u) (fun _ => u.step)) (fun v =>
    match v with
    | none => terminal u
    | some v => rippleLoop j v)

private theorem terminal_within {w : ℕ} (u : RippleState) :
    Within (@terminal w u) (u.written.length+1) := by
  unfold terminal
  refine widen (scope_within _ (then_within (reverseStep_within u.written []) ?_)) ?_
  · exact widen (done_within _) (Nat.zero_le _)
  · simp [bank_bits, Nat.add_comm]

private theorem terminal_exact {w : ℕ} (u : RippleState) :
    (@terminal w u).value = (u.written.reverse,u.carry) := by
  simp [terminal, reverseStep_value, value]

theorem rippleLoop_within {w : ℕ} (j : ℕ) (u : RippleState)
    (hl : u.left.length+u.written.length = w) (hr : u.right.length+u.written.length = w) :
    Within (@rippleLoop w j u) (2*w+1) := by
  induction j generalizing u with
  | zero => exact widen (terminal_within u) (by omega)
  | succ j ih =>
    rw [rippleLoop]
    apply then_within
    · apply widen (atomic_within (rippleFrame u) (fun _ => u.step))
      simp only [rippleFrame, bank_bits, List.length_cons, List.length_append, List.length_nil, zero_mul, zero_add]
      omega
    · simp only [value_atomic]
      cases hs : u.step with
      | none => exact widen (terminal_within u) (by omega)
      | some v =>
        obtain ⟨hl',hr'⟩ := RippleState.step_width hs
        exact ih v (hl'.trans hl) (hr'.trans hr)

theorem rippleLoop_value {w : ℕ} (j : ℕ) (u : RippleState)
    (hl : u.left.length = j) (hr : u.right.length = j) :
    (@rippleLoop w j u).value = (u.output.1.reverse, u.output.2) := by
  induction j generalizing u with
  | zero =>
    rw [rippleLoop, terminal_exact]
    have he : u.left = [] := List.length_eq_zero.mp hl
    have he' : u.right = [] := List.length_eq_zero.mp hr
    simp [RippleState.output, he, he', ripplePut]
  | succ j ih =>
    obtain ⟨a,b,c,k⟩ := u
    cases a with
    | nil => simp at hl
    | cons x a =>
      cases b with
      | nil => simp at hr
      | cons y b =>
        let u : RippleState := ⟨x::a,y::b,c,k⟩
        let z := x.toNat+y.toNat+k.toNat
        let v : RippleState := ⟨a,b,decide (z%2=1)::c,decide (2≤z)⟩
        have hs : u.step = some v := rfl
        change (@rippleLoop w (j+1) u).value = (u.output.1.reverse,u.output.2)
        rw [rippleLoop, value_then, value_atomic, hs]
        rw [RippleState.step_output hs]
        exact ih v (by simpa using hl) (by simpa using hr)

def ripple {w : ℕ} (a b : Word w) (c : Bool) : Program w (List Bool × Bool) :=
  rippleLoop w (rippleStart a b c)

theorem ripple_within {w : ℕ} (a b : Word w) (c : Bool) :
    Within (ripple a b c) (2*w+1) :=
  rippleLoop_within w _ (by simp [rippleStart]) (by simp [rippleStart])

theorem ripple_value {w : ℕ} (a b : Word w) (c : Bool) :
    (ripple a b c).value = ((rippleWord a b c).1.val, (rippleWord a b c).2) := by
  rw [ripple, rippleLoop_value w (rippleStart a b c) a.property b.property]
  exact Prod.ext rfl rfl

end Grid.WriterRun.Digits
