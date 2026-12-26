import Grid.RegLocalSeek

/-! Materialize a natural word by a tail pass over its digits. The
read prefix is represented by division by two; previously emitted
digits occupy a single accumulator. The writer streams this buffer. -/
namespace Grid.RegLocal
open Grid.CircuitRun Grid.ScanDigits Grid.Complexity.Stream

theorem lowDigits_encode (w n : ℕ) :
    Grid.LogGraph.Run.lowDigits w n = (encode w n).reverse := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [Grid.LogGraph.Run.lowDigits,encode,ih]

def word (w n : ℕ) : Word w :=
  ⟨(Grid.LogGraph.Run.lowPass w n []).reverse, by simp [Grid.LogGraph.Run.lowPass_space]⟩

theorem word_eq (w n : ℕ) : word w n = Word.ofNat w n := by
  apply Subtype.ext
  change (Grid.LogGraph.Run.lowPass w n []).reverse = (encode w n).reverse
  rw [Grid.LogGraph.Run.lowPass_value,lowDigits_encode]
  simp

theorem word_value {w n : ℕ} (h : n < 2^w) : (word w n).value = n := by
  rw [word_eq,Word.ofNat_value h]

def putDigits {σ : Type} (put : Put σ) (w n : ℕ) (s : σ) :=
  (Grid.LogGraph.Run.lowPass w n []).foldl put s

theorem putDigits_value {σ : Type} (put : Put σ) (w n : ℕ) (s : σ) :
    putDigits put w n s = (encode w n).foldl put s := by
  simp [putDigits,Grid.LogGraph.Run.lowPass_value,lowDigits_encode]

def putHeader {σ : Type} (put : Put σ) (w n : ℕ) (s : σ) :=
  putDigits put w n (put (putOnes put w s) false)

theorem putHeader_value {σ : Type} (put : Put σ) (w n : ℕ) (s : σ) :
    RegLocal.putHeader put w n s = Grid.Complexity.Stream.putHeader put n w s := by
  simp [RegLocal.putHeader,putDigits_value,Grid.Complexity.Stream.putHeader,writeDigits_spec]

def putRecordBits {σ : Type} (put : Put σ) (w : ℕ) (s : σ) (r : Record) : Option σ :=
  putRecordWord put r.1 (fun i => word w (r.2 i)) s

theorem putRecordBits_eq {σ : Type} (put : Put σ) (w : ℕ) (s : σ) (r : Record) :
    putRecordBits put w s r = emitRecord put w s r := by
  simp only [putRecordBits,emitRecord,fileBits,word_eq]
  rfl

/-- At each recursive digit-materialization entry the active word
occupies at most the unconsumed width and the output prefix occupies
exactly its complementary width. The input may remain live in a
separate allocated caller word. -/
theorem materialization_frame (w n k : ℕ) (h : n < 2^w) (hk : k ≤ w) :
    (n / 2^k).size ≤ w-k ∧
      (Grid.LogGraph.Run.lowPass (w-k) (n/2^k) (List.replicate k false)).length = w := by
  constructor
  · apply Nat.size_le.mpr
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [← pow_add,show w-k+k = w by omega]
    exact h
  · rw [Grid.LogGraph.Run.lowPass_space,List.length_replicate]
    omega

end Grid.RegLocal
