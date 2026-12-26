import Grid.WriterRunDigits

/-! Checked word arithmetic used by both sources and by the directory
adapter. The inner bit pass and the outer numeric loop have separate
scopes, so a replay counter stays charged throughout every ripple call. -/
namespace Grid.WriterRun
open Grid.CircuitRun

namespace Program

def bindOption {w : ℕ} {α β : Type} (p : Program w (Option α))
    (k : α → Program w (Option β)) : Program w (Option β) :=
  p.thenDo (fun z => match z with | none => .done none | some a => k a)

@[simp] theorem value_bindOption {w : ℕ} {α β : Type} (p : Program w (Option α))
    (k : α → Program w (Option β)) :
    (bindOption p k).value = p.value.bind (fun a => (k a).value) := by
  simp only [bindOption, value_then]
  cases p.value <;> rfl

theorem bindOption_within {w : ℕ} {α β : Type} {p : Program w (Option α)}
    {k : α → Program w (Option β)} {c : ℕ} (h : Within p c)
    (hk : ∀ a, p.value = some a → Within (k a) c) : Within (bindOption p k) c := by
  apply then_within h
  cases e : p.value with
  | none => exact widen (done_within none) (Nat.zero_le _)
  | some a => exact hk a e

/-- Widen the liveness of a child operation by the supplied caller data. -/
def save {w : ℕ} {α : Type} (f : List (Word w)) (p : Program w α) : Program w α :=
  .scope (bank f) p

@[simp] theorem value_save {w : ℕ} {α : Type} (f : List (Word w)) (p : Program w α) :
    (save f p).value = p.value := rfl

theorem save_within {w : ℕ} {α : Type} (f : List (Word w)) {p : Program w α} {c : ℕ}
    (h : Within p c) : Within (save f p) (f.length*w+c) := by
  simpa only [bank_bits,List.length_nil,Nat.add_zero] using scope_within (bank f) h

end Program

namespace ALU
open Program

def finish {w : ℕ} (accept : Bool) (r : List Bool × Bool) : Option (Word w) :=
  if h : r.1.length = w then if r.2 = accept then some ⟨r.1,h⟩ else none else none

def ripple {w : ℕ} (a b : Word w) (carry accept : Bool) : Program w (Option (Word w)) :=
  (Digits.ripple a b carry).thenDo (fun r => atomic (bank [] (r.2::r.1)) (fun _ => finish accept r))

theorem ripple_value {w : ℕ} (a b : Word w) (carry accept : Bool) :
    (ripple a b carry accept).value =
      if (rippleWord a b carry).2 = accept then some (rippleWord a b carry).1 else none := by
  unfold ripple
  rw [value_then, Digits.ripple_value, value_atomic]
  simp [finish, (rippleWord a b carry).1.property]

theorem ripple_within {w : ℕ} (a b : Word w) (carry accept : Bool) :
    Within (ripple a b carry accept) (2*w+1) := by
  apply then_within (Digits.ripple_within a b carry)
  rw [Digits.ripple_value]
  apply widen (atomic_within _ _)
  simp [(rippleWord a b carry).1.property]
  omega

def add {w : ℕ} (a b : Word w) : Program w (Option (Word w)) := ripple a b false false

theorem add_value {w : ℕ} (a b : Word w) : (add a b).value = a.add b := by
  rw [add, ripple_value, Word.add]
  cases e : (rippleWord a b false).2 <;> simp [e]

theorem add_within {w : ℕ} (a b : Word w) : Within (add a b) (2*w+1) := ripple_within a b false false

def complement {w : ℕ} (u : Word w) : Program w (Word w) :=
  atomic (bank [u,u]) (fun _ => u.complement)

def sub {w : ℕ} (a b : Word w) : Program w (Option (Word w)) :=
  (save [a] (complement b)).thenDo (fun c => ripple a c true true)

theorem sub_value {w : ℕ} (a b : Word w) : (sub a b).value = a.sub b := by
  unfold sub
  rw [value_then, value_save, complement, value_atomic, ripple_value, Word.sub]

theorem sub_within {w : ℕ} (a b : Word w) : Within (sub a b) (3*w+1) := by
  apply then_within
  · apply widen (save_within [a] (atomic_within (bank [b,b]) (fun _ => b.complement)))
    simp
    omega
  · exact widen (ripple_within a _ true true) (by omega)

def le {w : ℕ} (a b : Word w) : Program w Bool :=
  atomic (bank [a,b] [true]) (fun _ => a.le b)

@[simp] theorem le_value {w : ℕ} (a b : Word w) : (le a b).value = a.le b := rfl

theorem le_within {w : ℕ} (a b : Word w) : Within (le a b) (2*w+1) := by
  simpa using atomic_within (bank [a,b] [true]) (fun _ => a.le b)

def mulLoop {w : ℕ} (a : Word w) : ℕ → Word w → Program w (Option (Word w))
  | 0,s => save [a,s] (.done (some s))
  | j+1,s => bindOption (save [a,s,RegLocal.word w (j+1)] (add s a)) (mulLoop a j)

theorem mulLoop_value {w : ℕ} (a : Word w) (j : ℕ) (s : Word w) :
    (mulLoop a j s).value = a.mulLoop j s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => simp only [mulLoop, Word.mulLoop, value_bindOption, value_save, add_value, ih]

theorem mulLoop_within {w : ℕ} (a : Word w) (j : ℕ) (s : Word w) :
    Within (mulLoop a j s) (5*w+1) := by
  induction j generalizing s with
  | zero =>
    apply widen (save_within [a,s] (done_within (some s)))
    simp
    omega
  | succ j ih =>
    rw [mulLoop]
    apply bindOption_within
    · apply widen (save_within [a,s,RegLocal.word w (j+1)] (add_within s a))
      simp
      omega
    · intro v _
      exact ih v

def mul {w : ℕ} (a b : Word w) : Program w (Option (Word w)) :=
  mulLoop a b.value (RegLocal.word w 0)

@[simp] theorem mul_value {w : ℕ} (a b : Word w) : (mul a b).value = a.mul b := by
  simp only [mul, mulLoop_value, RegLocal.word_eq, Word.mul]

theorem mul_within {w : ℕ} (a b : Word w) : Within (mul a b) (5*w+1) := mulLoop_within a b.value _

def divLoop {w : ℕ} (d : Word w) : ℕ → Word w → Word w → Program w (Option (Word w × Word w))
  | 0,r,q => save [d,r,q] (.done (some (q,r)))
  | j+1,r,q =>
    let caller := [d,r,q,RegLocal.word w (j+1)]
    (save caller (le d r)).thenDo (fun yes => if yes then
      bindOption (save caller (sub r d)) (fun r' =>
        bindOption (save (r'::caller) (add q (RegLocal.word w 1))) (divLoop d j r'))
      else save caller (.done (some (q,r))))

theorem divLoop_value {w : ℕ} (d : Word w) (j : ℕ) (r q : Word w) :
    (divLoop d j r q).value = d.divLoop j r q := by
  induction j generalizing r q with
  | zero => rfl
  | succ j ih =>
    simp only [divLoop, value_then, value_save, le_value, Word.divLoop]
    split
    · simp only [value_bindOption, value_save, sub_value, add_value, RegLocal.word_eq, ih, Bind.bind]
    · rfl

theorem divLoop_within {w : ℕ} (d : Word w) (j : ℕ) (r q : Word w) :
    Within (divLoop d j r q) (8*w+1) := by
  induction j generalizing r q with
  | zero =>
    apply widen (save_within [d,r,q] (done_within (some (q,r))))
    simp
    omega
  | succ j ih =>
    rw [divLoop]
    apply then_within
    · apply widen (save_within _ (le_within d r))
      simp
      omega
    · split
      · apply bindOption_within
        · apply widen (save_within _ (sub_within r d))
          simp
          omega
        · intro r' _
          apply bindOption_within
          · apply widen (save_within _ (add_within q (RegLocal.word w 1)))
            simp
            omega
          · intro q' _
            exact ih r' q'
      · apply widen (save_within _ (done_within (some (q,r))))
        simp
        omega

def div {w : ℕ} (a d : Word w) : Program w (Option (Word w × Word w)) :=
  divLoop d a.value a (RegLocal.word w 0)

@[simp] theorem div_value {w : ℕ} (a d : Word w) : (div a d).value = a.divMod d := by
  simp only [div, divLoop_value, RegLocal.word_eq, Word.divMod]

theorem div_within {w : ℕ} (a d : Word w) : Within (div a d) (8*w+1) := divLoop_within d a.value a _

def powLoop {w : ℕ} (a : Word w) : ℕ → Word w → Program w (Option (Word w))
  | 0,s => save [a,s] (.done (some s))
  | j+1,s => bindOption (save [a,s,RegLocal.word w (j+1)] (mul s a)) (powLoop a j)

@[simp] theorem powLoop_value {w : ℕ} (a : Word w) (j : ℕ) (s : Word w) :
    (powLoop a j s).value = a.powLoop j s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => simp only [powLoop, Word.powLoop, value_bindOption, value_save, mul_value, ih]

theorem powLoop_within {w : ℕ} (a : Word w) (j : ℕ) (s : Word w) :
    Within (powLoop a j s) (8*w+1) := by
  induction j generalizing s with
  | zero =>
    apply widen (save_within [a,s] (done_within (some s)))
    simp
    omega
  | succ j ih =>
    rw [powLoop]
    apply bindOption_within
    · apply widen (save_within _ (mul_within s a))
      simp
      omega
    · intro v _
      exact ih v

end ALU
end Grid.WriterRun
