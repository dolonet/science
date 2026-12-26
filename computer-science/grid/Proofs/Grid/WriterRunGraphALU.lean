import Grid.WriterRunRegister
import Grid.WriterRunGraph

/-! Run the graph's natural word operations through the same bounded
binary routines as the circuit writer. The fallback is a zero register
and is unreachable on operands satisfying the stated range proofs. -/
namespace Grid.WriterRun.GraphALU
open Grid.LogGraph.Run Grid.RegLocal.Graph Program

private def recover {w : ℕ} (a : Grid.CircuitRun.Word w) : Word w := ⟨a.value,a.fits⟩

@[simp] private theorem recover_digits {w : ℕ} (a : Word w) : recover (digitsWord a) = a :=
  Fin.ext (digitsWord_value a)

def wordResult {w : ℕ} (p : Program w (Option (Grid.CircuitRun.Word w))) : Program w (Word w) :=
  p.thenDo (fun s => .done (s.elim (zero w) recover))

theorem wordResult_value {w : ℕ} (p : Program w (Option (Grid.CircuitRun.Word w)))
    (a : Word w) (h : p.value = some (digitsWord a)) : (wordResult p).value = a := by
  simp [wordResult,h,value]

theorem wordResult_within {w c : ℕ} (p : Program w (Option (Grid.CircuitRun.Word w)))
    (h : Within p c) : Within (wordResult p) c :=
  then_within h (widen (done_within _) (Nat.zero_le _))

def add {w : ℕ} (a b : Word w) : Program w (Word w) :=
  wordResult (ALU.add (digitsWord a) (digitsWord b))

theorem add_value {w : ℕ} (a b : Word w) (h : a.val+b.val < 2^w) :
    (add a b).value = Grid.LogGraph.Run.add a b h := by
  apply wordResult_value
  rw [ALU.add_value,Grid.CircuitRun.Word.add_exact _ _ (by simpa only [digitsWord_value] using h),
    digitsWord_eq (Grid.LogGraph.Run.add a b h),Grid.LogGraph.Run.add_value]
  simp only [digitsWord_value]

theorem add_within {w : ℕ} (a b : Word w) : Within (add a b) (2*w+1) :=
  wordResult_within _ (ALU.add_within _ _)

def sub {w : ℕ} (a b : Word w) : Program w (Word w) :=
  wordResult (ALU.sub (digitsWord a) (digitsWord b))

theorem sub_value {w : ℕ} (a b : Word w) (h : b.val ≤ a.val) :
    (sub a b).value = Grid.LogGraph.Run.sub a b h := by
  apply wordResult_value
  rw [ALU.sub_value,Grid.CircuitRun.Word.sub_exact (digitsWord a) (digitsWord b)
    (by simpa only [digitsWord_value] using h), digitsWord_eq (Grid.LogGraph.Run.sub a b h),
    Grid.LogGraph.Run.sub_value]
  simp only [digitsWord_value]

theorem sub_within {w : ℕ} (a b : Word w) : Within (sub a b) (3*w+1) :=
  wordResult_within _ (ALU.sub_within _ _)

def mul {w : ℕ} (a b : Word w) : Program w (Word w) :=
  wordResult (ALU.mul (digitsWord a) (digitsWord b))

theorem mul_value {w : ℕ} (a b : Word w) (h : a.val*b.val < 2^w) :
    (mul a b).value = Grid.LogGraph.Run.mul a b h := by
  apply wordResult_value
  rw [ALU.mul_value,Grid.CircuitRun.Word.mul_exact _ _ (by simpa only [digitsWord_value] using h),
    digitsWord_eq (Grid.LogGraph.Run.mul a b h),Grid.LogGraph.Run.mul_value]
  simp only [digitsWord_value]

theorem mul_within {w : ℕ} (a b : Word w) : Within (mul a b) (5*w+1) :=
  wordResult_within _ (ALU.mul_within _ _)

def div {w : ℕ} (a d : Word w) : Program w (Word w × Word w) :=
  (ALU.div (digitsWord a) (digitsWord d)).thenDo (fun z =>
    .done (z.elim (zero w,zero w) (fun p => (recover p.1,recover p.2))))

theorem div_value {w : ℕ} (hw : 0 < w) (a d : Word w) (hd : 0 < d.val) :
    (div a d).value = Grid.LogGraph.Run.divMod hw a d hd := by
  rw [div,value_then,ALU.div_value,Grid.CircuitRun.Word.divMod_exact _ _ (by simpa using hd)]
  apply Prod.ext
  · apply Fin.ext
    simpa [value,recover,Grid.LogGraph.Run.divMod_quot] using
      Grid.CircuitRun.Word.ofNat_value (w:=w) ((Nat.div_le_self a.val d.val).trans_lt a.isLt)
  · apply Fin.ext
    simpa [value,recover,Grid.LogGraph.Run.divMod_rem] using
      Grid.CircuitRun.Word.ofNat_value (w:=w) ((Nat.mod_le a.val d.val).trans_lt a.isLt)

theorem div_within {w : ℕ} (a d : Word w) : Within (div a d) (8*w+1) :=
  then_within (ALU.div_within _ _) (widen (done_within _) (Nat.zero_le _))

def pow {w : ℕ} (a s : Word w) (j : ℕ) : Program w (Word w) :=
  wordResult (ALU.powLoop (digitsWord a) j (digitsWord s))

theorem pow_value {w : ℕ} (a s : Word w) (j : ℕ) (ha : 0 < a.val)
    (h : s.val*a.val^j < 2^w) (hj : j < 2^w) :
    (pow a s j).value = Grid.LogGraph.Run.power a j s h hj := by
  apply wordResult_value
  rw [ALU.powLoop_value]
  exact graph_power a s j ha h hj

theorem pow_within {w : ℕ} (a s : Word w) (j : ℕ) : Within (pow a s j) (8*w+1) :=
  wordResult_within _ (ALU.powLoop_within _ _ _)

/-- At the numeric interface, the held graph words are converted to
their exact little-endian bit patterns before entering the caller bank. -/
def hold {w : ℕ} {α : Type} (a : List (Word w)) (p : Program w α) : Program w α :=
  save (a.map digitsWord) p

@[simp] theorem hold_value {w : ℕ} {α : Type} (a : List (Word w)) (p : Program w α) :
    (hold a p).value = p.value := rfl

theorem hold_within {w c : ℕ} {α : Type} (a : List (Word w)) (p : Program w α) (h : Within p c) :
    Within (hold a p) (a.length*w+c) := by
  simpa only [List.length_map] using save_within (a.map digitsWord) h

end Grid.WriterRun.GraphALU
