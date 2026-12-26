import Grid.GuardRunRows
import Grid.GuardRunGeometry

/-! Read the complete directory and check rectangularity. The head
continues through the declared row block. Geometric checks have a
separate read-only cursor on the same payload. -/
namespace Grid.GuardRun
open Grid.Complexity.CookTableau (Scan)
open Grid.RectReader Grid.ScanDigits Grid.BookTape

abbrev HeaderOK (h : Layout) :=
  0 < h.dimension ∧ 0 < h.cells ∧ h.dimension ≤ h.bound ∧
    h.cells ≤ h.bound ∧ h.terms ≤ h.bound ∧ h.digitWidth = pointWidth h.cells

def checkHeader (h : Layout) : Scan Bool :=
  let w := CircuitRun.binarySize h.cells
  ⟨decide (0 < h.dimension ∧ 0 < h.cells ∧ h.dimension ≤ h.bound ∧
    h.cells ≤ h.bound ∧ h.terms ≤ h.bound ∧ h.digitWidth = max 1 w),w+8⟩

@[simp] theorem checkHeader_true (h : Layout) : (checkHeader h).value = true ↔ HeaderOK h := by
  simp only [checkHeader,HeaderOK,pointWidth,decide_eq_true_eq]

theorem checkHeader_visits (h : Layout) {M : ℕ} (hm : h.cells ≤ M) : (checkHeader h).visits ≤ M+8 :=
  Nat.add_le_add_right ((CircuitRun.binarySize_spec _).trans_le ((BookTape.size_le_nat _).trans hm)) _

def checkTail (h : Layout) (payload tail : List Bool) : Scan (Option Layout) :=
  if tail.isEmpty then
    let z := geometryScan h payload
    ⟨if z.value then some h else none,z.visits+1⟩
  else ⟨none,1⟩

@[simp] theorem checkTail_value (h : Layout) (payload tail : List Bool) :
    (checkTail h payload tail).value = (if tail.isEmpty && rectangleOK h payload then some h else none) := by
  cases ht : tail.isEmpty <;> simp only [checkTail,ht,Bool.false_eq_true,if_false,Bool.false_and,
    if_true,Bool.true_and,geometryScan_value]

def bodyScan {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (h : Layout) (payload : List Bool) :
    Scan (Option Layout) :=
  next (skipScan (h.cells*(h.dimension*h.digitWidth)) payload) fun rows =>
  next (rowsScan c h.bound h.cells h.terms rows) (checkTail h payload)

@[simp] theorem bodyScan_value {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow)
    (h : Layout) (payload : List Bool) :
    (bodyScan c h payload).value =
      (skipFixed (h.cells*(h.dimension*h.digitWidth)) payload).bind (fun rows =>
        (rowsRead h.bound h.cells allow h.terms rows).bind (fun tail =>
          if tail.isEmpty && rectangleOK h payload then some h else none)) := by
  simp only [bodyScan,next_value,skipScan_value,rowsScan_value,checkTail_value]

def readScan {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (bits : List Bool) : Scan (Option Layout) :=
  next (headerScan bits) fun (h,payload) =>
    let pre := checkHeader h
    if pre.value then
      let z := bodyScan c h payload
      ⟨z.value,pre.visits+z.visits+1⟩
    else ⟨none,pre.visits+1⟩

@[simp] theorem readScan_value {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (bits : List Bool) :
    (readScan c bits).value = RectReader.read allow bits := by
  simp only [readScan,RectReader.read,next_value,headerScan_value,Bind.bind]
  congr 1
  funext x
  rcases x with ⟨h,payload⟩
  by_cases hh : HeaderOK h
  · simp only [if_pos hh,if_pos ((checkHeader_true h).mpr hh),bodyScan_value]
  · simp only [if_neg hh,if_neg (fun h' => hh ((checkHeader_true h).mp h'))]

def rowsCap (cap : ℕ → ℕ) (M : ℕ) := M*(rowCap cap M M+1)+1

theorem bodyScan_visits {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (h : Layout)
    (payload : List Bool) {M : ℕ} (hp : payload.length ≤ M) (hB : h.bound ≤ M) (ht : h.terms ≤ M)
    (hd : h.dimension ≤ M) (hm : h.cells ≤ M) (hw : h.digitWidth ≤ M) (hh : HeaderOK h) :
    (bodyScan c h payload).visits ≤ M+1+(rowsCap c.cap M+(geometryCap M+1)+1)+1 := by
  unfold bodyScan
  apply next_visits _ _ (M+1) (rowsCap c.cap M+(geometryCap M+1)+1)
  · exact (skipScan_visits _ _).trans (Nat.add_le_add_right hp 1)
  intro rows hr
  have hrows := (skip_tail hr).trans hp
  apply next_visits _ _ (rowsCap c.cap M) (geometryCap M+1)
  · have H := rowsScan_visits c h.bound h.cells h.terms hh.2.2.2.1 rows hrows hB
    have hb : sideCap M h.bound ≤ sideCap M M := by
      unfold sideCap
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hB) _) _
    have hp : rowCap c.cap M h.bound ≤ rowCap c.cap M M := by
      unfold rowCap
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hb) _) _
    exact H.trans (Nat.add_le_add_right (Nat.mul_le_mul ht (Nat.add_le_add_right hp 1)) 1)
  intro tail _
  unfold checkTail
  split
  · exact Nat.add_le_add_right (geometryScan_visits h payload hp hw hd hm) 1
  · exact Nat.le_add_left _ _

def readCap (cap : ℕ → ℕ) (M : ℕ) := 5*(M+2)+1+(M+8+(M+1+(rowsCap cap M+(geometryCap M+1)+1)+1)+1)+1

theorem readScan_visits {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (bits : List Bool) :
    (readScan c bits).visits ≤ readCap c.cap bits.length := by
  let M := bits.length
  let body := M+1+(rowsCap c.cap M+(geometryCap M+1)+1)+1
  unfold readScan readCap
  apply next_visits _ _ (5*(M+2)+1) (M+8+body+1) (headerScan_visits bits)
  intro pair hr
  rcases pair with ⟨h,payload⟩
  obtain ⟨hb,ht,hd,hm,hw,hp⟩ := header_fields_bound ((headerScan_value bits).symm.trans hr)
  dsimp only
  by_cases hh : HeaderOK h
  · rw [if_pos ((checkHeader_true h).mpr hh)]
    exact Nat.add_le_add_right (Nat.add_le_add (checkHeader_visits h hm)
      (bodyScan_visits c h payload hp hb ht hd hm hw hh)) 1
  · rw [if_neg (fun he => hh ((checkHeader_true h).mp he))]
    exact Nat.add_le_add_right ((checkHeader_visits h hm).trans (Nat.le_add_right ..)) 1

def runWith {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (bits : List Bool) : Scan Bool :=
  let out := readScan c bits
  ⟨out.value.isSome,out.visits+1⟩

@[simp] theorem runWith_value {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (bits : List Bool) :
    (runWith c bits).value = valid allow bits := by
  simp only [runWith,readScan_value,valid]

theorem runWith_visits {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (bits : List Bool) :
    (runWith c bits).visits ≤ readCap c.cap bits.length+1 := Nat.add_le_add_right (readScan_visits c bits) 1

end Grid.GuardRun
