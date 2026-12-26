import Grid.GraphRunFrames

/-! Composition in the fixed-register model. A boundary state contains
an observed command and its actual resident words. Scratch banks are
disjoint and can be reused between calls. The input and the sink are
separate tapes. -/
namespace Grid.LogGraph.Run
open Tape Complexity.Stream
variable {states alphabet : ℕ}

theorem loop_frame {w m k : ℕ} (a : Word w) (h : a.val+k ≤ m) (hm : m < 2^w) :
    a.val < 2^w ∧ k < 2^w :=
  ⟨a.isLt,((Nat.le_add_left _ _).trans h).trans_lt hm⟩

theorem bit_frame (w i : ℕ) (h : i ≤ w) : i < 2^w :=
  h.trans_lt ((Nat.lt_succ_self _).trans_le (Estimates.twoPow _))

theorem ripple_frame (w : ℕ) (a b out : List Bool)
    (ha : a.length+out.length ≤ w) (hb : b.length+out.length ≤ w) :
    a.length+b.length+out.length+1 ≤ 2*w+1 := by omega

theorem signed_frame (M : Machine states alphabet) (x : List Bool)
    (r : Record) (hr : r ∈ signedRecords M x.get) (b : Block) (hb : b ∈ code r.1)
    (e : Expr) (he : e ∈ b.pos ++ b.neg) :
    e.peak ≤ 34 ∧ e.largest r.2 < 2^wordBits M x.length :=
  exact_stack_bits M x.get r hr b hb e he

/-- Two loop-counter pairs and two boot counters, decoded pair and
local state, arithmetic with carry, seek, signed stack, record,
and literal traversal. These banks can coexist with the resident
packet. The final five bits cover finite scratch flags. -/
abbrev Scratch (w : ℕ) :=
  Words 6 w × Words 16 w × Words 12 w × Words 4 w × Words 34 w ×
    Words 6 w × Words 6 w × Fin 32

def Scratch.payload {w : ℕ} (S : Scratch w) : List Bool :=
  let slots := (List.ofFn S.1) ++ (List.ofFn S.2.1) ++ (List.ofFn S.2.2.1) ++
    (List.ofFn S.2.2.2.1) ++ (List.ofFn S.2.2.2.2.1) ++
    (List.ofFn S.2.2.2.2.2.1) ++ (List.ofFn S.2.2.2.2.2.2.1)
  (slots.bind Word.digits) ++ lowDigits 5 S.2.2.2.2.2.2.2.val

theorem Scratch.payload_length {w : ℕ} (S : Scratch w) :
    S.payload.length = 84*w+5 := by
  simp only [Scratch.payload,List.length_append,words_data_length,List.length_ofFn,lowDigits_length]

theorem simultaneous (M : Machine states alphabet) (n : ℕ) (R : Resident M n)
    (S : Scratch (wordBits M n)) :
    (R.payload ++ S.payload).length = workspaceBits M n ∧
    (R.payload ++ S.payload).length ≤ workspaceConstant M * logWidth n := by
  rw [List.length_append,Resident.payload_length,Scratch.payload_length]
  have h : 12*wordBits M n+3+(84*wordBits M n+5) = workspaceBits M n := by
    unfold workspaceBits
    omega
  rw [h]
  exact ⟨rfl,logarithmic_workspace M n⟩

def countInput : List Bool → ℕ → ℕ
  | [], seen => seen
  | _::bits, seen => countInput bits (seen+1)

theorem countInput_value (bits : List Bool) (seen : ℕ) :
    countInput bits seen = seen+bits.length := by
  induction bits generalizing seen with
  | nil => rfl
  | cons _ bits ih => rw [countInput,ih,List.length_cons]; omega

def prepare (M : Machine states alphabet) (bits : List Bool) : Layout M bits.length :=
  let n := countInput bits 0
  have hn : n = bits.length := by simpa only [zero_add] using countInput_value bits 0
  hn ▸ layout M n

theorem prepare_value (M : Machine states alphabet) (bits : List Bool) :
    prepare M bits = layout M bits.length := by
  have transport (a b : ℕ) (h : a = b) : (h ▸ layout M a : Layout M b) = layout M b := by
    cases h
    rfl
  exact transport _ _ _

/-- This function uses the packed command driver as its actual entry
point. The sink is arbitrary and is never read by the reducer. -/
def run {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool) (s : σ) :=
  drive put M x (fun r _ => r) (prepare M x) s

theorem run_value {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool) (s : σ) :
    run put M x s = (streamBits (vertexCount M x.length+3) (wordBits M x.length)
      (signedRecords M x.get)).foldl put s := by
  rw [run,drive_value,emitWith_value,emit_spec]

def output (M : Machine states alphabet) (x : List Bool) : List Bool :=
  (run (fun l bit => bit :: l) M x []).reverse

theorem output_value (M : Machine states alphabet) (x : List Bool) :
    output M x = Tape.bitList M x := by
  simp only [output,run,drive_value,emitWith_value,Tape.bitList]

private theorem foldPreserves {α σ : Type} (P : σ → Prop) (f : σ → α → σ)
    (hf : ∀ s a, P s → P (f s a)) (xs : List α) (s : σ) (hs : P s) :
    P (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons a _ ih => exact ih _ (hf s a hs)

private theorem dispatch_preserves {σ : Type} (put : Put σ) (P : σ → Prop)
    (hp : ∀ s b, P s → P (put s b)) (M : Machine states alphabet) (x : List Bool)
    (F : Frame M x.length) (s : σ) (hs : P s) : P (dispatch put M x F s) := by
  obtain ⟨L,c⟩ := F
  cases c with
  | header =>
    simp only [dispatch,writeHeader_value,putHeader_spec]
    exact foldPreserves P put hp _ s hs
  | start | guard | ends =>
    simp only [dispatch,writeKnown_value,putRecord_spec]
    exact foldPreserves P put hp _ s hs
  | edge i j =>
    simp only [dispatch,pair_value,putAtPair]
    split
    · exact hs
    · rw [putRecord_spec]
      exact foldPreserves P put hp _ s hs

theorem drive_preserves {σ : Type} (put : Put σ) (P : σ → Prop)
    (M : Machine states alphabet) (x : List Bool) (observe : σ → Resident M x.length → σ)
    (hp : ∀ s b, P s → P (put s b))
    (ho : ∀ s r, P s → P (observe s r)) (L : Layout M x.length) (s : σ) (hs : P s) :
    P (drive put M x observe L s) := by
  have step (s : σ) (c : Command M x.length) (h : P s) :
      P (fire put M x ⟨L,encodeCommand c⟩ (observe s ⟨L,encodeCommand c⟩)) := by
    rw [fire_correct]
    exact dispatch_preserves put P hp M x _ _ (ho _ _ h)
  simp only [drive,iterate_value,foreach_eq]
  apply foldPreserves P
  · intro s a h
    exact foldPreserves P _ (fun t b ht => step t (.edge a b) ht) _ s h
  · apply step _ .ends
    exact foldPreserves P _ (fun t i ht => step t (.guard i) ht) _ _
      (step _ .start (step _ .header hs))

/-- The measured execution observes only the maximum resident size.
The output copy belongs to the proof receiver. -/
def observeBounds (M : Machine states alphabet) (x : List Bool) : ℕ × List Bool :=
  drive (fun s b => (s.1,b::s.2)) M x
    (fun s r => (max s.1 r.payload.length,s.2)) (prepare M x) (0,[])

theorem observed_bound (M : Machine states alphabet) (x : List Bool)
    (S : Scratch (wordBits M x.length)) :
    (observeBounds M x).1 + S.payload.length ≤ workspaceConstant M * logWidth x.length := by
  have h : (observeBounds M x).1 ≤ 12*wordBits M x.length+3 := by
    unfold observeBounds
    apply drive_preserves (σ:=ℕ × List Bool) _ (fun s => s.1 ≤ 12*wordBits M x.length+3)
    · intro s _ hs
      exact hs
    · intro s r hs
      exact max_le hs r.payload_length.le
    · exact Nat.zero_le _
  rw [Scratch.payload_length]
  have h' := Nat.add_le_add_right h (84*wordBits M x.length+5)
  have he : 12*wordBits M x.length+3+(84*wordBits M x.length+5) = workspaceBits M x.length := by
    unfold workspaceBits
    omega
  exact h'.trans (he ▸ logarithmic_workspace M x.length)

theorem polynomial_capacity (M : Machine states alphabet) (n : ℕ) :
    2^wordBits M n ≤
      2^(2*(states+M.factor+1)+9) * (2*(n+2))^(2*(alphabet*M.factor+2)) := by
  let C := states+M.factor+1
  let D := alphabet*M.factor+2
  have he : wordBits M n = (2*C+9) + logWidth n * (2*D) := by
    simp only [wordBits,labelBits,C,D]
    ring
  rw [he,pow_add,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (logWidth_upper n) _)

theorem bootstrap_position (M : Machine states alphabet) (n j : ℕ) (h : j ≤ n) :
    j < 2^wordBits M n ∧ j < 2^logWidth n :=
  ⟨h.trans_lt (scalar_fit M n n (by simp)),
   (h.trans (Nat.le_add_right ..)).trans_lt (input_lt_width n)⟩

theorem run_reduction (M : Machine states alphabet) (x : List Bool) :
    decodeStream (output M x) = some (vertexCount M x.length+3,tape (signedRecords M x.get)) ∧
    realizes (vertexCount M x.length+3) 1 1 2
      (instanceScale M x.get) (signedRecords M x.get) (Accepts M x.get) ∧
    (∀ S : Scratch (wordBits M x.length),
      (observeBounds M x).1 + S.payload.length ≤ workspaceConstant M * logWidth x.length) ∧
    (output M x).length ≤ (2*wordBits M x.length+1) +
        (2*polynomialScale M x.length)*(2*(3*(wordBits M x.length+2)+1)) := by
  rw [output_value]
  obtain ⟨a,b,_,d⟩ := binary_with_resources M x
  exact ⟨a,b,observed_bound M x,d⟩

end Grid.LogGraph.Run
