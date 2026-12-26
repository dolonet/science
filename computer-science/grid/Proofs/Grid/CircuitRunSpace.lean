import Grid.CircuitRunMain

/-! Working storage at the register-program boundary. The register
program has a read-only input scanner and a bit sink. Positions of
these external tapes are not copied into a list of working cells. -/
namespace Grid.CircuitRun
open Grid.TimeCircuit Grid.Complexity.CookTableau Grid.Complexity.Guard Grid.Complexity.Stream

def serializeWords {w : ℕ} (a : List (Word w)) : List Bool :=
  a.bind Subtype.val

theorem serializeWords_length {w : ℕ} (a : List (Word w)) :
    (serializeWords a).length = a.length*w := by
  induction a with
  | nil => simp [serializeWords]
  | cons a t ih =>
    change (a.val ++ serializeWords t).length = (t.length+1)*w
    rw [List.length_append, a.property, ih, Nat.succ_mul, Nat.add_comm]

def Layout.words {w : ℕ} (a : Layout w) : List (Word w) :=
  [a.inputLength,a.symbols,a.stride,a.clock,a.band,a.sectionSize,a.gates]

def LoopState.words {w : ℕ} (a : LoopState w) : List (Word w) :=
  [a.next,a.remaining,Word.ofNat w a.remaining.value]

def WordFile.words {w : ℕ} (a : WordFile w) : List (Word w) :=
  [a .m,a .k,a .j,a .a,a .b,a .c]

def baseWords {S B T w : ℕ} (layout : Layout w) (u : LoopState w)
    (addr : Address S B T) (f : WordFile w) : List (Word w) :=
  layout.words ++ u.words ++ (addressRegisters addr).map (Word.ofNat w) ++ f.words

theorem baseWords_bound {S B T w : ℕ} (layout : Layout w) (u : LoopState w)
    (addr : Address S B T) (f : WordFile w) (hS : 0 < S) (hB : 0 < B) :
    (serializeWords (baseWords layout u addr f)).length ≤ 20*w := by
  rw [serializeWords_length]
  apply Nat.mul_le_mul_right
  have H := (address_registers_bound hS hB addr).1
  simp only [baseWords, Layout.words, LoopState.words, WordFile.words, List.length_append,
    List.length_map, List.length_cons, List.length_nil]
  omega

/-- An arithmetic frame retains its original two operands, the operands
being scanned, the provisional answer and the carry in a Boolean cell.
Multiply and divide additionally have a remaining-count word, a running
accumulator and, for divide, a quotient. Through these macros the
caller continues to retain its frame. -/
inductive ArithmeticFrame (w : ℕ)
  | ripple (x y written : Word w) (carry : Bool)
  | multiply (x count acc : Word w)
  | divide (d count remainder quotient : Word w)
  | power (base count acc : Word w)

def ArithmeticFrame.words {w : ℕ} : ArithmeticFrame w → List (Word w)
  | .ripple x y z _ => [x,y,z]
  | .multiply x count acc => [x,count,acc]
  | .divide d count r q => [d,count,r,q]
  | .power x count acc => [x,count,acc]

theorem ArithmeticFrame.words_bound {w : ℕ} (a : ArithmeticFrame w) :
    a.words.length ≤ 4 := by
  cases a <;> simp [ArithmeticFrame.words]

/-- Each visited outer state fits, including both the structural fuel
used by the definition and the actual binary remaining counter. The
child emitted by a step has exactly one more processed address. -/
theorem loop_advance_frame {m w : ℕ} (a : LoopState w) (k : ℕ)
    (hk : k+1 = a.remaining.value) (hm : a.next.value+k+1 ≤ m) (hw : m < 2^w) :
    ∃ b : LoopState w, advance a = some b ∧ b.next.value = a.next.value+1 ∧
      b.remaining.value = k ∧ (serializeWords (a.words ++ b.words)).length = 6*w := by
  have h₁ : 0 < a.remaining.value := by omega
  have h₂ : a.next.value+a.remaining.value < 2^w := by omega
  refine ⟨_, advance_correct a h₁ h₂, Word.ofNat_value (by omega), ?_, ?_⟩
  · rw [show a.remaining.value-1 = k by omega]
    exact Word.ofNat_value (by omega)
  · rw [serializeWords_length]
    rfl

theorem arithmetic_counters {w : ℕ} (a b : Word w) :
    (∀ j ≤ b.value, j < 2^w) ∧ (∀ j ≤ a.value, j < 2^w) ∧
    (∀ j ≤ w, j.size ≤ w.size) :=
  ⟨fun _ h => h.trans_lt b.fits, fun _ h => h.trans_lt a.fits, fun _ h => Nat.size_le_size h⟩

/-- The scanner uses the current suffix of the read-only input, a
binary seek word and its structural remaining count. The input-count
pass, before allocation, grows a standalone binary counter. -/
theorem scanner_words {w : ℕ} (a : Word w) (input : List Bool) :
    ∀ j ≤ a.value, j < 2^w ∧
      (serializeWords [Word.ofNat w j, Word.ofNat w j]).length = 2*w ∧
      readAt j (Word.ofNat w j) input = input.get? j := by
  intro j hj
  have h := hj.trans_lt a.fits
  exact ⟨h,by rw [serializeWords_length]; rfl, readAt_correct _ (Word.ofNat_value h) input⟩

/-- During a signed expression these simultaneous live operands are
the already allocated layout, loop counter, decoded location, record
file and expression stack. The extra arithmetic operands can be stored
alongside them. The generator does not read the sink. -/
theorem occupied_during_expression {S B T w : ℕ} (a : Layout w) (u : LoopState w)
    (d : Address S B T) (f : WordFile w) (tag : Tag) (b : Block) (e : Expr)
    (ha : 0 < S) (hb : 0 < B) (hfit : fitsStack w (tag,unpackFile f))
    (hm : b ∈ code tag) (he : e ∈ b.pos ++ b.neg) (hw : 1 < 2^w) :
    ∃ r : StackResult w, evalStack f e [] = some r ∧
      ∀ (active : List (Word w)) (_h : active.length ≤ r.occupied)
        (x : ArithmeticFrame w),
        (serializeWords (baseWords a u d f ++ active ++ x.words)).length ≤ 58*w := by
  obtain ⟨r, hr, hp, _⟩ := stack_peak_words f tag b e hfit hm he hw
  refine ⟨r,hr,?_⟩
  intro active h x
  have hz := x.words_bound
  have hk := (address_registers_bound ha hb d).1
  rw [serializeWords_length]
  apply Nat.mul_le_mul_right
  simp only [baseWords, Layout.words, LoopState.words, WordFile.words, List.length_append,
    List.length_map, List.length_cons, List.length_nil]
  omega

/-- The allocated size includes the largest layout and local decoder
frames together with pointer, count, arithmetic, and signed-output
lanes. Fixed control for the source and templates is an external
parameter. The underlying word-phase width is logarithmic. -/
def storageBits (width fixedControl : ℕ) : ℕ := 128*width + fixedControl

theorem storage_logarithmic (S c d n fixedControl : ℕ) :
    storageBits (capacity S c d n) fixedControl =
      128*((2*d+2)*(n+1).size + (scaleConstant S c d).size + 7) + fixedControl := by
  simp [storageBits, capacity]

end Grid.CircuitRun
