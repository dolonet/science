import Grid.RowBridgeSpace

/-! Working values for the header pass and the output pass. Counted
rows use at most one counter increment per source bit. The size
header simultaneously bounds the directory and all sign lists. -/
namespace Grid.RowBridge
open Grid.ScanDigits Grid.Complexity.Stream

def observedCount : Scan ℕ → ℕ
  | .width _ c | .cells _ _ _ c => c
  | .rows _ _ (.done _ _ c) => c
  | .rows _ _ .bad => 0

def countStep := scanBit (fun (n : ℕ) _ => n+1)

theorem one_count_step (s : Scan ℕ) (b : Bool) :
    observedCount (countStep s b) ≤ observedCount s+1 := by
  cases s with
  | width w v => cases w <;> cases b <;> exact Nat.le_succ _
  | cells w k v c => cases k <;> exact Nat.le_succ _
  | rows w n state =>
    cases state with
    | bad => exact Nat.zero_le _
    | done p t c =>
      cases p with
      | tag => cases b <;> simp [countStep,scanBit,bodyBit,observedCount,startBody]
      | sign =>
        cases w with
        | zero =>
          simp only [countStep,scanBit,bodyBit,pushAddress]
          split <;> simp [observedCount]
        | succ w => exact Nat.le_succ _
      | digits s k a =>
        cases k with
        | zero =>
          simp only [countStep,scanBit,bodyBit,pushAddress]
          split <;> simp [observedCount]
        | succ k => exact Nat.le_succ _

theorem prefix_count_bound (l : List Bool) (start : Scan ℕ) :
    observedCount (l.foldl countStep start) ≤ observedCount start+l.length := by
  induction l generalizing start with
  | nil => simp
  | cons a t ih =>
    have H := (ih (countStep start a)).trans
      (Nat.add_le_add_right (one_count_step start a) t.length)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using H

theorem counted_rows (n w : ℕ) (xs : List Record) :
    (rows n xs).length ≤ (streamBits n w xs).length := by
  rw [rows,List.length_map,streamBits,List.length_append]
  have H : xs.bind (recordBits w) = (xs.bind rawRecord).bind (termBits w) :=
    (List.bind_assoc ..).symm
  rw [H]
  exact (term_count_bound w (xs.bind rawRecord)).trans (Nat.le_add_left ..)

theorem refWidth_bound (n w length : ℕ) (hn : n < 2 ^ w) {terms : ℕ} (ht : terms ≤ length) :
    refWidth (printedBound n terms) ≤ max w length.size+3 := by
  let k := max w length.size
  have hn' : n < 2^k := hn.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left w length.size))
  have hl : length < 2^k := (Nat.lt_size_self length).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right w length.size))
  have h : 0 < 2^k := by positivity
  simp only [refWidth,Grid.CircuitRun.binarySize_spec,Nat.size_le,printedBound]
  change n+terms+3+2 < 2^(k+3)
  rw [pow_add]
  change n+terms+3+2 < 2^k * 8
  omega

theorem printHeader_bound (n w rows size : ℕ) (hn : n < 2^w) (hrows : rows ≤ size) :
    let B := printedBound n rows
    n ≤ B ∧ rows ≤ B ∧ 3 ≤ B ∧
      headerWidth n ≤ w+1 ∧ refWidth B ≤ max w size.size+3 ∧ B ≤ n+size+3 := by
  refine ⟨by unfold printedBound; omega,by unfold printedBound; omega,by unfold printedBound; omega,
    ?_,refWidth_bound n w size hn hrows,by unfold printedBound; omega⟩
  have hn' := Nat.size_le.mpr hn
  simp [headerWidth,width]
  omega

theorem parser_and_count (n w k : ℕ) (xs : List Record) :
    let bits := streamBits n w xs
    let s := (bits.take k).foldl countStep (startScan 0)
    (scanWorkspace w s).length ≤ 7*(w+w.size+1) ∧
      (observedCount s).size ≤ bits.length.size := by
  dsimp only
  refine ⟨(scanWorkspace_fits (fun (n : ℕ) _ => n+1) n w k xs 0).1,?_⟩
  have h := prefix_count_bound ((streamBits n w xs).take k) (startScan 0)
  apply Nat.size_le_size
  exact h.trans (by simp [startScan,observedCount])

theorem directory_count {n B j k : ℕ} (h : j+k = n) (hb : n ≤ B) :
    j.size ≤ B.size ∧ k.size ≤ B.size ∧ (0<k → (j+1).size ≤ B.size) := by
  exact ⟨Nat.size_le_size (by omega),Nat.size_le_size (by omega),
    fun _ => Nat.size_le_size (by omega)⟩

end Grid.RowBridge
