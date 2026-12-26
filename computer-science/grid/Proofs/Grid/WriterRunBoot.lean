import Grid.WriterRunHeads
import Grid.WriterRunAttach
import Grid.WriterRunBook

/-! Read the actual binary input length before any fixed-width banks are
allocated. The returned equality is erased. The adapters use a common
larger width because their count can be quadratic in a vertex bound. -/
namespace Grid.WriterRun
open Grid.CircuitRun Grid.CircuitTape Grid.Complexity.Stream Program

def lengthScan (x : List Bool) : Program 0 ℕ :=
  (Heads.count x []).thenDo (fun seen =>
    atomic (bank [] (seen ++ seen)) (fun _ => littleValue seen))

@[simp] theorem lengthScan_value (x : List Bool) : (lengthScan x).value = x.length := by
  simp only [lengthScan,value_then,value_atomic,Heads.count_value,countInput_spec,littleValue,zero_add]

theorem lengthScan_within (x : List Bool) : Within (lengthScan x) (2*x.length.size+1) := by
  apply then_within
  · apply widen (Heads.count_within x [] (by simp))
    simp [littleValue]
    omega
  · apply widen (atomic_within _ _)
    have he := input_prefix_fits x x.length
    rw [List.take_length] at he
    rw [Heads.count_value]
    simp only [bank_bits,List.length_nil,zero_mul,zero_add,List.length_append]
    omega

def readLength (x : List Bool) : Program 0 {n : ℕ // n = x.length} :=
  attach (lengthScan x) (fun n => n = x.length) (lengthScan_value x)

theorem readLength_within (x : List Bool) : Within (readLength x) (2*x.length.size+1) :=
  attach_within _ _ _ (lengthScan_within x)

theorem adapterCapacity (n w : ℕ) (xs : List Record) (hn : n < 2^w) (hx : xs.length ≤ 2^(w+2)) :
    n+(xs.bind rawRecord).length+5 < 2^RowBridge.adapterWidth w := by
  have ht := Grid.RowBridge.rows_at_most_twice n xs
  simp only [RowBridge.rows,List.length_map] at ht
  rw [pow_add] at hx
  have hp := Nat.two_pow_pos w
  have hf : n+(xs.bind rawRecord).length+5 < 2^(w+5) := by
    rw [pow_add]
    change _ < 2^w*32
    omega
  exact hf.trans_le (Nat.pow_le_pow_right (by decide) (by unfold RowBridge.adapterWidth; omega))

theorem widenedFitsStack {w W : ℕ} (h : w ≤ W) {r : Record} (hr : fitsStack w r) :
    fitsStack W r := by
  intro b hb e he
  exact ⟨(hr b hb e he).1,(hr b hb e he).2.trans_le (Nat.pow_le_pow_right (by decide) h)⟩

end Grid.WriterRun
