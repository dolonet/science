import Grid.GraphTapeExecution

/-! Disjoint register blocks for the simultaneous bit-writer allowance. -/
namespace Grid.LogGraph.Tape
open Complexity.Stream
variable {states alphabet : ℕ}

abbrev Words (slots width : ℕ) := Fin slots → Fin (2^width)

/-- Metadata and loop counters, decoded pair, four double-size arithmetic
temporaries, input seek, signed stack, record, output traversal, flags. -/
abbrev LiveBlocks (w : ℕ) :=
  Words 16 w × Words 16 w × Words 4 (2*w) × Words 4 w ×
    Words 34 w × Words 6 w × Words 12 w × Fin (2^8)

theorem liveBlocks_count (w : ℕ) : Fintype.card (LiveBlocks w) = 2^(96*w+8) := by
  simp only [LiveBlocks,Words,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    ← pow_mul,← pow_add]
  congr 1
  ring

noncomputable def encodeWorkspace (M : Machine states alphabet) (n : ℕ) :
    LiveBlocks (wordBits M n) ≃ Fin (2^workspaceBits M n) :=
  (Fintype.equivFin _).trans (finCongr (liveBlocks_count (wordBits M n)))

theorem radix_words (M : Machine states alphabet) (x : List Bool) :
    let n := x.length
    let s := workSize M n
    let a := alphabet^s
    let w := wordBits M n
    (s*a).size ≤ w ∧ ((n+2)*(s*a)).size ≤ w ∧ (states*((n+2)*(s*a))).size ≤ w := by
  dsimp only
  let n := x.length
  let S := workSize M n
  let A := alphabet^S
  have ha : S*A ≤ (n+2)*(S*A) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hb : (n+2)*(S*A) ≤ configCount M n :=
    Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt M.initial.isLt)
  have hc : configCount M n ≤ vertexCount M n := Nat.le_succ _
  have h := scalar_words M x
  dsimp only at h
  have hw := h (vertexCount M n) (by simp [n])
  exact ⟨(Nat.size_le_size (ha.trans (hb.trans hc))).trans hw,
    (Nat.size_le_size (hb.trans hc)).trans hw,(Nat.size_le_size hc).trans hw⟩

theorem arithmetic_words (w d a : ℕ) (p : ℕ × ℕ) (b : Bool)
    (hw : 0 < w) (h : d*p.1+p.2 = a) (hr : p.2 < d)
    (hd : d.size ≤ w) (ha : a.size ≤ w) :
    (ScanDigits.shiftBit p.2 b).size ≤ 2*w ∧ (2*p.1+1).size ≤ 2*w ∧
      (multiply a d).size ≤ 2*w := by
  obtain ⟨h₁,h₂⟩ := divide_step_words p b h hr (Nat.size_le.mp hd) (Nat.size_le.mp ha)
  have hh : w+1 ≤ 2*w := by omega
  exact ⟨(Nat.size_le.mpr h₁).trans hh,(Nat.size_le.mpr h₂).trans hh,
    Nat.size_le.mpr (multiply_words (Nat.size_le.mp ha) (Nat.size_le.mp hd))⟩

/-- Each prefix can compute the next bounded power in the same arithmetic
block. The numeral grows only to the actual tape-code capacity. -/
def powerLoop (base : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n+1, acc => powerLoop base n (multiply acc base)

theorem powerLoop_spec (b n a : ℕ) : powerLoop b n a = a*b^n := by
  induction n generalizing a with
  | zero => simp [powerLoop]
  | succ n ih => rw [powerLoop,ih,multiply_spec,pow_succ]; ring

theorem code_capacity_words (M : Machine states alphabet) (x : List Bool) {j : ℕ}
    (hj : j ≤ workSize M x.length) :
    (powerLoop alphabet j 1).size ≤ wordBits M x.length := by
  rw [powerLoop_spec,one_mul]
  exact suffix_radix_word M x hj

/-- A concrete read-only head schedule implements the single input lookup.
The access records the forward movements and charges the return to origin. -/
theorem input_access (M : Machine states alphabet) (x : List Bool) (i : Fin x.length) :
    (ScanDigits.access x i.val 1).value = (inputBit x i.val).toNat ∧
    (ScanDigits.access x i.val 1).moves = inputMoves x i ∧
    (i.val+1).size ≤ wordBits M x.length := by
  refine ⟨?_,?_,(input_seek M x i).2.2⟩
  · rw [ScanDigits.access_value]
    induction x with
    | nil => exact Fin.elim0 i
    | cons b x ih =>
      cases i using Fin.cases with
      | zero => simp [ScanDigits.decode,ScanDigits.shiftBit,inputBit]
      | succ i => exact ih i
  · rw [ScanDigits.Access.moves,ScanDigits.access_forward (l:=x) (start:=i.val) (w:=1) i.isLt]
    rfl

end Grid.LogGraph.Tape
