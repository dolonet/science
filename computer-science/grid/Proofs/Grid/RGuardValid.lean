import Grid.RGuardRows
import Grid.RGuardGeometry

/-! Total validation on raw files, including short fields, overfull
records, invalid reference numbers and trailing bits. -/
namespace Grid.Register.RGuard

open RectReader
open Physical.Static (Limit)
variable {ι : Type} {C : Context ι}

def headerOK (s : Bits) : Bool :=
  let h := layout s
  decide (0 < h.dimension ∧ 0 < h.cells ∧ h.dimension ≤ h.bound ∧
    h.cells ≤ h.bound ∧ h.terms ≤ h.bound ∧ h.digitWidth = pointWidth h.cells)

def fileEnd (s : Bits) (l : Limit) :=
  rowsEnd s (layout s).bound (layout s).cells l (layout s).terms (rowsStart s)

def validScan (s : Bits) (l : Limit) : Bool :=
  decide (pointsStart s ≤ s.length) && headerOK s && decide (rowsStart s ≤ s.length) &&
    decide (fileEnd s l = s.length) && geometry s

theorem headerOK_code : Test C (fun i => headerOK (C i).input) := by
  have hw := (Have.const (C:=C) 1).max (cells_code.digits)
  exact (((Have.const 0).lt dimension_code).and (((Have.const 0).lt cells_code).and
    ((dimension_code.le bound_code).and ((cells_code.le bound_code).and
    ((terms_code.le bound_code).and (pointWidth_code.eq hw)))))).congr (by
      intro i; simp [headerOK,pointWidth])

theorem fileEnd_code (l : Limit) : Have C (fun i => fileEnd (C i).input l) :=
  rowsEnd_code l bound_code cells_code terms_code rowsStart_code

theorem validScan_code (l : Limit) : Test C (fun i => validScan (C i).input l) :=
  ((((pointsStart_code.le Have.length).and headerOK_code).and (rowsStart_code.le Have.length)).and
    ((fileEnd_code l).eq Have.length)).and geometry_code

theorem cursor_empty (s : Bits) (p : ℕ) : cursorView s p = some [] ↔ p = s.length := by
  unfold cursorView
  by_cases h : p ≤ s.length
  · rw [if_pos h,Option.some.injEq]
    constructor
    · intro he
      have hl := congrArg List.length he
      rw [List.length_drop] at hl
      simp only [List.length_nil] at hl
      omega
    · intro he; simp [he]
  · rw [if_neg h]
    simp [show p ≠ s.length from fun e => h e.le]

theorem skip_at (s : Bits) (p n : ℕ) (hp : p ≤ s.length) :
    skipFixed n (s.drop p) = cursorView s (p+n) := by
  simp only [skipFixed,(ScanDigits.Cursor.skip_spec n ⟨s.drop p,0⟩).1,
    (ScanDigits.Cursor.skip_spec n ⟨s.drop p,0⟩).2,zero_add,min_eq_left_iff,
    List.length_drop,List.drop_drop,cursorView]
  by_cases h : p+n ≤ s.length
  · rw [if_pos h, if_pos (by omega : n ≤ s.length-p),Nat.add_comm n p]
  · rw [if_neg h, if_neg (by omega : ¬ n ≤ s.length-p)]

theorem valid_eq (s : Bits) (l : Limit) : RectReader.valid l.policy s = validScan s l := by
  unfold RectReader.valid RectReader.read
  rw [headers_at]
  by_cases hp : pointsStart s ≤ s.length
  · rw [if_pos (show headerEnd s 5 ≤ s.length from hp)]
    simp only [Bind.bind,Option.some_bind]
    have he : headerOK s = true ↔ 0 < (layout s).dimension ∧ 0 < (layout s).cells ∧
        (layout s).dimension ≤ (layout s).bound ∧ (layout s).cells ≤ (layout s).bound ∧
        (layout s).terms ≤ (layout s).bound ∧ (layout s).digitWidth = pointWidth (layout s).cells := by
      simp [headerOK]
    by_cases hh : headerOK s = true
    · have good := he.mp hh
      rw [if_pos good,skip_at s (headerEnd s 5) _ hp]
      change (((cursorView s (rowsStart s)).bind fun v =>
        (rowsRead (layout s).bound (layout s).cells l.policy (layout s).terms v).bind (fun t =>
          if t.isEmpty && rectangleOK (layout s) (s.drop (pointsStart s)) then some (layout s) else none))).isSome = _
      have assoc {α β γ : Type} (x : Option α) (f : α → Option β) (g : β → Option γ) :
          x.bind (fun a => (f a).bind g) = (x.bind f).bind g := by cases x <;> rfl
      rw [assoc,rows_at _ _ _ _ _ _ (header_bound_le s)]
      change ((cursorView s (fileEnd s l)).bind (fun t => if t.isEmpty &&
        rectangleOK (layout s) (s.drop (pointsStart s)) then some (layout s) else none)).isSome = _
      rw [← geometry_eq s good.2.1 (pointWidth_fits s good.2.2.2.2.2)]
      by_cases hr : rowsStart s ≤ s.length
      · have ho : ((cursorView s (fileEnd s l)).bind (fun t => if t.isEmpty && geometry s then
            some (layout s) else none)).isSome = true ↔ fileEnd s l = s.length ∧ geometry s = true := by
          rw [← cursor_empty]
          cases cursorView s (fileEnd s l) with
          | none => simp [Option.bind]
          | some v => cases v <;> simp [Option.bind]; cases geometry s <;> rfl
        apply Bool.eq_iff_iff.mpr
        rw [ho]
        simp [validScan,hp,hh,hr]
      · have eq : cursorView s (fileEnd s l) = none := by
          have hx := rows_at s (layout s).bound (layout s).cells (layout s).terms (rowsStart s) l
            (header_bound_le s)
          rw [show cursorView s (rowsStart s) = none from if_neg hr] at hx
          exact hx.symm
        rw [eq]
        simp [validScan,hr,Option.bind]
    · rw [if_neg (fun x => hh (he.mpr x))]
      have hf : headerOK s = false := Bool.eq_false_iff.mpr hh
      simp [validScan,hf]
  · rw [if_neg (show ¬ headerEnd s 5 ≤ s.length from hp)]
    simp [validScan,hp,Bind.bind,Option.bind]

theorem valid_code (l : Limit) : Test C (fun i => RectReader.valid l.policy (C i).input) :=
  (validScan_code l).congr (fun i => (valid_eq (C i).input l).symm)

end Grid.Register.RGuard
