import Grid.GuardRunLoops

/-! Read geometric tests from the point block. The repeated
comparisons retain only the currently read coordinate and restart the
head from the block origin for each access. -/
namespace Grid.GuardRun
open Grid.Complexity.CookTableau (Scan)
open Grid.RectReader Grid.ScanDigits Grid.BookTape

def coordinateScan (h : Layout) (s : List Bool) (r i : ℕ) : Scan ℕ :=
  let a := access s (pointOffset h r i) h.digitWidth
  ⟨a.value,a.moves+h.digitWidth+4⟩

@[simp] theorem coordinateScan_value (h : Layout) (s : List Bool) (r i : ℕ) :
    (coordinateScan h s r i).value = pointValue h s r i := rfl

def coordinateCap (M : ℕ) := 3*M+4

theorem coordinateScan_visits (h : Layout) (s : List Bool) (r i : ℕ) {M : ℕ}
    (hs : s.length ≤ M) (hw : h.digitWidth ≤ M) : (coordinateScan h s r i).visits ≤ coordinateCap M := by
  let c : Cursor := ⟨s,0⟩
  let off := pointOffset h r i
  let R := (c.skip off).read h.digitWidth 0
  have hp : R.2.position+R.2.unread.length = s.length := by
    rw [cursor_read_span,cursor_span]
    exact Nat.zero_add _
  change 2*R.2.position+h.digitWidth+4 ≤ 3*M+4
  omega

def positiveScan (h : Layout) (s : List Bool) : Scan Bool :=
  allScan (fun r => allScan (fun i =>
    let x := coordinateScan h s r i
    ⟨decide (0 < x.value),x.visits+1⟩) h.dimension) h.cells

@[simp] theorem positiveScan_value (h : Layout) (s : List Bool) :
    (positiveScan h s).value = positivePoints h s := by
  simp only [positiveScan,allScan_value,positivePoints,coordinateScan_value]

def positiveCap (M : ℕ) := M*(M*(coordinateCap M+2)+2)+1

theorem positiveScan_visits (h : Layout) (s : List Bool) {M : ℕ}
    (hs : s.length ≤ M) (hw : h.digitWidth ≤ M) (hd : h.dimension ≤ M) (hm : h.cells ≤ M) :
    (positiveScan h s).visits ≤ positiveCap M := by
  unfold positiveScan positiveCap
  have H := allScan_visits (fun r => allScan (fun i =>
    let x := coordinateScan h s r i
    ⟨decide (0 < x.value),x.visits+1⟩) h.dimension) h.cells (M*(coordinateCap M+2)+1) ?_
  · exact H.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _)
  intro r _
  apply (allScan_visits _ _ (coordinateCap M+1) ?_).trans
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _
  intro i _
  exact Nat.add_le_add_right (coordinateScan_visits h s r i hs hw) 1

def coordsEqual (h : Layout) (s : List Bool) (r j i : ℕ) : Scan Bool :=
  let a := coordinateScan h s r i
  let b := coordinateScan h s j i
  ⟨decide (a.value = b.value),a.visits+b.visits+1⟩

@[simp] theorem coordsEqual_value (h : Layout) (s : List Bool) (r j i : ℕ) :
    (coordsEqual h s r j i).value = decide (pointValue h s r i = pointValue h s j i) := rfl

theorem coordsEqual_visits (h : Layout) (s : List Bool) (r j i : ℕ) {M : ℕ}
    (hs : s.length ≤ M) (hw : h.digitWidth ≤ M) : (coordsEqual h s r j i).visits ≤ 2*coordinateCap M+1 := by
  rw [two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add (coordinateScan_visits h s r i hs hw)
    (coordinateScan_visits h s j i hs hw)) _

def differentScan (h : Layout) (s : List Bool) (r j : ℕ) : Scan Bool :=
  let q := allScan (coordsEqual h s r j) h.dimension
  ⟨!q.value,q.visits+1⟩

def pointDistinctScan (h : Layout) (s : List Bool) : Scan Bool :=
  allScan (fun r => allScan (differentScan h s r) r) h.cells

@[simp] theorem pointDistinctScan_value (h : Layout) (s : List Bool) :
    (pointDistinctScan h s).value = pointDistinct h s := by
  simp only [pointDistinctScan,differentScan,allScan_value,coordsEqual_value,pointDistinct]

def distinctCap (M : ℕ) := M*(M*(M*(2*coordinateCap M+2)+3)+2)+1

theorem pointDistinctScan_visits (h : Layout) (s : List Bool) {M : ℕ}
    (hs : s.length ≤ M) (hw : h.digitWidth ≤ M) (hd : h.dimension ≤ M) (hm : h.cells ≤ M) :
    (pointDistinctScan h s).visits ≤ distinctCap M := by
  unfold pointDistinctScan distinctCap
  apply (allScan_visits _ _ (M*(M*(2*coordinateCap M+2)+3)+1) ?_).trans
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _
  intro r hr
  apply (allScan_visits _ _ (M*(2*coordinateCap M+2)+2) ?_).trans
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hr.le.trans hm)) _
  intro j _
  have he := allScan_visits (coordsEqual h s r j) h.dimension (2*coordinateCap M+1)
    (fun i _ => coordsEqual_visits h s r j i hs hw)
  exact Nat.add_le_add_right (he.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _)) _

def maximumScan (h : Layout) (s : List Bool) (i : ℕ) : Scan ℕ :=
  maxAux (fun r => coordinateScan h s r i) h.cells 0 0

@[simp] theorem maximumScan_value (h : Layout) (s : List Bool) (i : ℕ) :
    (maximumScan h s i).value = axisMaximum h s i := by
  simp only [maximumScan,maxAux_value,coordinateScan_value,axisMaximum]

def maximumCap (M : ℕ) := M*(coordinateCap M+1)+1

theorem maximumScan_visits (h : Layout) (s : List Bool) (i : ℕ) {M : ℕ}
    (hs : s.length ≤ M) (hw : h.digitWidth ≤ M) (hm : h.cells ≤ M) :
    (maximumScan h s i).visits ≤ maximumCap M := by
  have H := maxAux_visits (fun r => coordinateScan h s r i) h.cells 0 0 (coordinateCap M)
    (fun r _ => coordinateScan_visits h s r i hs hw)
  rw [zero_add] at H
  simpa only [maximumScan,maximumCap] using
    H.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _)

def productScan (h : Layout) (s : List Bool) : Scan (Option ℕ) :=
  productAux (maximumScan h s) h.cells h.dimension 1 0

@[simp] theorem productScan_value (h : Layout) (s : List Bool) :
    (productScan h s).value = productFits (axisMaximum h s) h.cells h.dimension 1 := by
  simp only [productScan,productAux_value,maximumScan_value]

def geometryCap (M : ℕ) := positiveCap M+distinctCap M+(M*(maximumCap M+2)+1)+2

def geometryScan (h : Layout) (s : List Bool) : Scan Bool :=
  let p := positiveScan h s
  let d := pointDistinctScan h s
  let n := productScan h s
  ⟨p.value && d.value && decide (n.value = some h.cells),p.visits+d.visits+n.visits+2⟩

@[simp] theorem geometryScan_value (h : Layout) (s : List Bool) :
    (geometryScan h s).value = rectangleOK h s := by
  simp only [geometryScan,positiveScan_value,pointDistinctScan_value,productScan_value,rectangleOK]

theorem geometryScan_visits (h : Layout) (s : List Bool) {M : ℕ}
    (hs : s.length ≤ M) (hw : h.digitWidth ≤ M) (hd : h.dimension ≤ M) (hm : h.cells ≤ M) :
    (geometryScan h s).visits ≤ geometryCap M := by
  have H := productAux_visits (maximumScan h s) h.cells h.dimension 1 0 (maximumCap M)
    (fun i _ => maximumScan_visits h s i hs hw hm)
  rw [zero_add] at H
  have hp : (productScan h s).visits ≤ M*(maximumCap M+2)+1 := by
    simpa only [productScan] using H.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (positiveScan_visits h s hs hw hd hm) (pointDistinctScan_visits h s hs hw hd hm)) hp) _

end Grid.GuardRun
