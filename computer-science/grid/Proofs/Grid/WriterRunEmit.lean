import Grid.WriterRunRegister

/-! True bit writes for the framed directory. A digit pass uses a binary
quotient, a countdown and the partial output word. The printer then
walks those digits once from their most significant end. -/
namespace Grid.WriterRun.Emit
open Grid.Complexity.Stream Grid.CircuitRun Program

def bit {σ : Type} {w : ℕ} (put : Put σ) (s : σ) (b : Bool) : Program w σ :=
  atomic (bank [] [b]) (fun _ => put s b)

@[simp] theorem bit_value {σ : Type} {w : ℕ} (put : Put σ) (s : σ) (b : Bool) :
    (@bit σ w put s b).value = put s b := rfl

theorem bit_within {σ : Type} {w : ℕ} (put : Put σ) (s : σ) (b : Bool) :
    Within (@bit σ w put s b) 1 := by
  simpa [bit] using atomic_within (bank (w:=w) [] [b]) (fun _ => put s b)

def listBits {σ : Type} {w : ℕ} (put : Put σ) : List Bool → σ → Program w σ
  | [],s => .done s
  | b::tail,s => (Program.scope (bank [] tail) (bit put s b)).thenDo (listBits put tail)

theorem listBits_value {σ : Type} {w : ℕ} (put : Put σ) (l : List Bool) (s : σ) :
    (@listBits σ w put l s).value = l.foldl put s := by
  induction l generalizing s with
  | nil => rfl
  | cons a t ih => simp only [listBits, value_then, value_scope, bit_value, ih, List.foldl_cons]

theorem listBits_within {σ : Type} {w : ℕ} (put : Put σ) (l : List Bool) (s : σ) :
    Within (@listBits σ w put l s) l.length := by
  induction l generalizing s with
  | nil => exact done_within s
  | cons a t ih =>
    apply then_within
    · simpa only [bank_bits,List.length_nil,zero_mul,zero_add,List.length_cons] using
        scope_within (bank [] t) (bit_within put s a)
    · exact widen (ih _) (Nat.le_succ _)

def buffer {w : ℕ} : ℕ → ℕ → List Bool → Program w (List Bool)
  | 0,_,out => .scope (bank [] out) (.done out)
  | k+1,n,out =>
    (atomic (bank [RegLocal.word w (k+1),RegLocal.word w n] out)
      (fun _ => (n/2,decide (n%2=1)::out))).thenDo (fun s => buffer k s.1 s.2)

theorem buffer_value {w : ℕ} (k n : ℕ) (out : List Bool) :
    (@buffer w k n out).value = Grid.LogGraph.Run.lowPass k n out := by
  induction k generalizing n out with
  | zero => rfl
  | succ k ih => simp only [buffer, value_then, value_atomic, Grid.LogGraph.Run.lowPass, ih]

theorem buffer_within {w : ℕ} (k n : ℕ) (out : List Bool) :
    Within (@buffer w k n out) (2*w+k+out.length) := by
  induction k generalizing n out with
  | zero =>
    apply widen (scope_within (bank [] out) (done_within out))
    simp
  | succ k ih =>
    apply then_within
    · apply widen (atomic_within _ _)
      simp
    · rw [value_atomic]
      apply widen (ih (n/2) (decide (n%2=1)::out))
      simp only [List.length_cons]
      omega

def digits {σ : Type} {w : ℕ} (put : Put σ) (k n : ℕ) (s : σ) : Program w σ :=
  (buffer k n []).thenDo (fun bits => listBits put bits s)

theorem digits_value {σ : Type} {w : ℕ} (put : Put σ) (k n : ℕ) (s : σ) :
    (@digits σ w put k n s).value = writeDigits put n k s := by
  rw [digits, value_then, listBits_value, buffer_value, writeDigits_spec]
  exact RegLocal.putDigits_value put k n s

theorem digits_within {σ : Type} {w : ℕ} (put : Put σ) (k n : ℕ) (s : σ) (hk : k ≤ w) :
    Within (@digits σ w put k n s) (3*w) := by
  apply then_within
  · exact widen (buffer_within k n []) (by simp; omega)
  · apply widen (listBits_within put _ s)
    rw [buffer_value,Grid.LogGraph.Run.lowPass_space]
    simp
    omega

def ones {σ : Type} {w : ℕ} (put : Put σ) : ℕ → σ → Program w σ
  | 0,s => .done s
  | j+1,s => (save [RegLocal.word w (j+1)] (bit put s true)).thenDo (ones put j)

theorem ones_value {σ : Type} {w : ℕ} (put : Put σ) (j : ℕ) (s : σ) :
    (@ones σ w put j s).value = putOnes put j s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => simp [ones, putOnes, ih]

theorem ones_within {σ : Type} {w : ℕ} (put : Put σ) (j : ℕ) (s : σ) :
    Within (@ones σ w put j s) (w+1) := by
  induction j generalizing s with
  | zero => exact widen (done_within s) (Nat.zero_le _)
  | succ j ih =>
    apply then_within
    · simpa using save_within [RegLocal.word w (j+1)] (bit_within put s true)
    · exact ih _

def unary {σ : Type} {w : ℕ} (put : Put σ) (j : ℕ) (s : σ) : Program w σ :=
  (ones put j s).thenDo (fun u => bit put u false)

theorem unary_value {σ : Type} {w : ℕ} (put : Put σ) (j : ℕ) (s : σ) :
    (@unary σ w put j s).value = Grid.RowBridge.putUnary put j s := by
  simp [unary, RowBridge.putUnary, ones_value]

theorem unary_within {σ : Type} {w : ℕ} (put : Put σ) (j : ℕ) (s : σ) :
    Within (@unary σ w put j s) (w+1) := by
  apply then_within (ones_within put j s)
  exact widen (bit_within put _ false) (Nat.le_add_left _ _)

end Grid.WriterRun.Emit
