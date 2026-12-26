import Grid.ScanDigitsRead

/-! Signed sums use addresses into the point tape. Given two signed lists, the
comparison folds their difference one coordinate at a time. The charged
passes include each read and its return to the tape origin. -/
namespace Grid.ScanDigits

structure SignedRow (m : ℕ) where
  row : Fin m
  negative : Bool

def SignedRow.flip {m : ℕ} (a : SignedRow m) : SignedRow m :=
  ⟨a.row, !a.negative⟩

def SignedRow.value {m : ℕ} (a : SignedRow m) (x : ℤ) : ℤ :=
  if a.negative then -x else x

@[simp] theorem SignedRow.flip_value {m : ℕ} (a : SignedRow m) (x : ℤ) :
    a.flip.value x = -a.value x := by
  cases a with
  | mk i b => cases b <;> simp [SignedRow.value, SignedRow.flip]

@[simp] theorem SignedRow.value_magnitude {m : ℕ} (a : SignedRow m) (x : ℤ) :
    (a.value x).natAbs = x.natAbs := by
  by_cases hb : a.negative = true <;> simp [SignedRow.value, hb]

def atAxis {d m : ℕ} (p : Fin m → Point d) (terms : List (SignedRow m)) (i : Fin d) : ℤ :=
  (terms.map fun a => a.value (p a.row i)).sum

def signedSum {d m : ℕ} (p : Fin m → Point d) (terms : List (SignedRow m)) : Point d :=
  fun i => atAxis p terms i

@[simp] theorem atAxis_cons {d m : ℕ} (p : Fin m → Point d) (a : SignedRow m)
    (t : List (SignedRow m)) (i : Fin d) :
    atAxis p (a :: t) i = a.value (p a.row i) + atAxis p t i := by
  simp [atAxis]

theorem atAxis_concat {d m : ℕ} (p : Fin m → Point d) (s t : List (SignedRow m)) (i : Fin d) :
    atAxis p (s ++ t) i = atAxis p s i + atAxis p t i := by
  simp [atAxis, List.sum_append]

theorem atAxis_flip {d m : ℕ} (p : Fin m → Point d) (t : List (SignedRow m)) (i : Fin d) :
    atAxis p (t.map SignedRow.flip) i = -atAxis p t i := by
  induction t with
  | nil => simp [atAxis]
  | cons a t ih =>
    simp only [List.map_cons, atAxis_cons]
    change a.flip.value (p a.row i) + atAxis p (t.map SignedRow.flip) i =
      -(a.value (p a.row i) + atAxis p t i)
    simp [ih, neg_add, add_comm]

structure AxisRun where
  total : ℤ
  passes : ℕ
  moves : ℕ
  deriving Repr

def foldStep {d m : ℕ} (N : ℕ) (l : List Bool) (i : Fin d) (s : AxisRun)
    (a : SignedRow m) : AxisRun :=
  let v := coordinate N l a.row i
  ⟨s.total + a.value v.value, s.passes + 1, s.moves + v.moves⟩

def sumRun {d m : ℕ} (N : ℕ) (l : List Bool) (i : Fin d)
    (terms : List (SignedRow m)) : AxisRun :=
  terms.foldl (foldStep N l i) ⟨0, 0, 0⟩

theorem fold_total {d m N : ℕ} {p : Fin m → Point d} {i : Fin d}
    (h : ∀ r, 0 ≤ p r i ∧ p r i ≤ (N : ℤ)) (terms : List (SignedRow m)) (s : AxisRun) :
    (terms.foldl (foldStep N (pointBits N p) i) s).total = s.total + atAxis p terms i := by
  induction terms generalizing s with
  | nil => simp [atAxis]
  | cons a terms ih =>
    rw [List.foldl_cons, ih, atAxis_cons]
    change s.total + a.value (coordinate N (pointBits N p) a.row i).value +
      atAxis p terms i = s.total + (a.value (p a.row i) + atAxis p terms i)
    rw [coordinate_value a.row i (h a.row), add_assoc]

theorem fold_passes {d m N : ℕ} (l : List Bool) (i : Fin d)
    (terms : List (SignedRow m)) (s : AxisRun) :
    (terms.foldl (foldStep N l i) s).passes = s.passes + terms.length := by
  induction terms generalizing s with
  | nil => simp
  | cons a terms ih => simp [ih, foldStep, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm]

theorem fold_moves {d m N : ℕ} (p : Fin m → Point d) (i : Fin d)
    (terms : List (SignedRow m)) (s : AxisRun) :
    (terms.foldl (foldStep N (pointBits N p) i) s).moves ≤
      s.moves + terms.length * (2 * (pointBits N p).length) := by
  induction terms generalizing s with
  | nil => simp
  | cons a terms ih =>
    apply le_trans (ih _)
    have h := coordinate_bound (N := N) p a.row i
    change s.moves + (coordinate N (pointBits N p) a.row i).moves +
      terms.length * (2 * (pointBits N p).length) ≤
      s.moves + (terms.length + 1) * (2 * (pointBits N p).length)
    rw [Nat.add_mul, one_mul]
    omega

theorem axis_magnitude {d m N : ℕ} {p : Fin m → Point d} (i : Fin d)
    (h : ∀ r, 0 ≤ p r i ∧ p r i ≤ (N : ℤ)) (terms : List (SignedRow m)) :
    (atAxis p terms i).natAbs ≤ terms.length * N := by
  induction terms with
  | nil => simp [atAxis]
  | cons a terms ih =>
    rw [atAxis_cons, List.length_cons]
    apply (Int.natAbs_add_le _ _).trans
    have hr : (p a.row i).natAbs ≤ N :=
      Int.ofNat_le.mp ((Int.natAbs_of_nonneg (h a.row).1).symm ▸ (h a.row).2)
    rw [a.value_magnitude, Nat.succ_mul]
    omega

structure Comparison where
  equal : Bool
  passes : ℕ
  moves : ℕ
  deriving Repr

def scanAxes {d m : ℕ} (N : ℕ) (l : List Bool) (terms : List (SignedRow m)) :
    (j : ℕ) → j ≤ d → Comparison → Comparison
  | 0, _, prev => prev
  | j + 1, h, prev =>
      let a := sumRun N l ⟨j, h⟩ terms
      scanAxes N l terms j (Nat.le_of_succ_le h)
        ⟨prev.equal && decide (a.total = 0), prev.passes + a.passes, prev.moves + a.moves⟩

def compare {d m : ℕ} (N : ℕ) (l : List Bool) (s t : List (SignedRow m)) : Comparison :=
  scanAxes N l (s ++ t.map SignedRow.flip) d le_rfl ⟨true, 0, 0⟩

theorem scanAxes_equal {d m N : ℕ} {p : Fin m → Point d}
    (h : ∀ r i, 0 ≤ p r i ∧ p r i ≤ (N : ℤ)) (terms : List (SignedRow m))
    (j : ℕ) (hj : j ≤ d) (a : Comparison) :
    (scanAxes N (pointBits N p) terms j hj a).equal = true ↔
      a.equal = true ∧ ∀ i : Fin d, i.val < j → atAxis p terms i = 0 := by
  induction j generalizing a with
  | zero => simp [scanAxes]
  | succ j ih =>
    simp only [scanAxes, ih, Bool.and_eq_true, decide_eq_true_eq]
    have haxis : (sumRun N (pointBits N p) ⟨j, hj⟩ terms).total = atAxis p terms ⟨j, hj⟩ := by
      simpa only [sumRun, zero_add] using fold_total (fun r => h r ⟨j, hj⟩) terms ⟨0, 0, 0⟩
    rw [haxis]
    constructor
    · rintro ⟨⟨ha, he⟩, hl⟩
      refine ⟨ha, fun i hi => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | hi'
      · exact hl i hi'
      · exact (Fin.ext hi' : i = ⟨j, hj⟩) ▸ he
    · rintro ⟨ha, hl⟩
      exact ⟨⟨ha, hl _ (Nat.lt_succ_self j)⟩, fun i hi => hl i (by omega)⟩

theorem compare_correct {d m N : ℕ} {p : Fin m → Point d}
    (h : ∀ r i, 0 ≤ p r i ∧ p r i ≤ (N : ℤ)) (s t : List (SignedRow m)) :
    (compare (d := d) N (pointBits N p) s t).equal = true ↔ signedSum p s = signedSum p t := by
  rw [compare, scanAxes_equal h]
  simp only [true_and, atAxis_concat, atAxis_flip, ← sub_eq_add_neg, sub_eq_zero]
  exact ⟨fun h => funext (fun i => h i i.isLt), fun h i _ => congrFun h i⟩

theorem scanAxes_passes {d m N : ℕ} (l : List Bool) (terms : List (SignedRow m))
    (j : ℕ) (hj : j ≤ d) (a : Comparison) :
    (scanAxes N l terms j hj a).passes = a.passes + j * terms.length := by
  induction j generalizing a with
  | zero => simp [scanAxes]
  | succ j ih =>
    rw [scanAxes, ih]
    simp [sumRun, fold_passes, Nat.succ_mul, Nat.add_assoc, Nat.add_comm]

theorem scanAxes_moves {d m N : ℕ} (p : Fin m → Point d) (terms : List (SignedRow m))
    (j : ℕ) (hj : j ≤ d) (a : Comparison) :
    (scanAxes N (pointBits N p) terms j hj a).moves ≤
      a.moves + j * (terms.length * (2 * (pointBits N p).length)) := by
  induction j generalizing a with
  | zero => simp [scanAxes]
  | succ j ih =>
    rw [scanAxes]
    apply (ih ..).trans
    have ha : (sumRun N (pointBits N p) ⟨j, hj⟩ terms).moves ≤
        terms.length * (2 * (pointBits N p).length) := by
      simpa only [sumRun, zero_add] using fold_moves (N := N) p ⟨j, hj⟩ terms ⟨0, 0, 0⟩
    rw [Nat.add_mul, one_mul]
    dsimp only
    omega

theorem compare_passes {d m : ℕ} (N : ℕ) (l : List Bool) (s t : List (SignedRow m)) :
    (compare (d := d) N l s t).passes = d * (s.length + t.length) := by
  simp [compare, scanAxes_passes]

theorem compare_moves {d m : ℕ} (N : ℕ) (p : Fin m → Point d) (s t : List (SignedRow m)) :
    (compare (d := d) N (pointBits N p) s t).moves ≤
      2 * d * (s.length + t.length) * (pointBits N p).length := by
  simpa [compare, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    scanAxes_moves (N := N) p (s ++ t.map SignedRow.flip) d le_rfl ⟨true, 0, 0⟩

end Grid.ScanDigits
