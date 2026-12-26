import Grid.RGuardNumeral

/-! Read any coordinate at its physical position in the point block.
The width guard is what makes the same capped reader exact during
geometry checks, even when the file is eventually rejected. -/
namespace Grid.Register.RGuard

open RectReader BookTape ScanDigits
variable {ι : Type} {C : Context ι} {r j : ι → ℕ}

def pointsStart (s : Bits) := headerEnd s 5

def rowsStart (s : Bits) :=
  let h := layout s
  pointsStart s + h.cells*(h.dimension*h.digitWidth)

def pointAt (s : Bits) (r j : ℕ) :=
  let h := layout s
  numeral s (pointsStart s + pointOffset h r j) h.digitWidth (wordCap s)

theorem bound_code : Have C (fun i => (layout (C i).input).bound) := headerNumber_code (Have.const 0)
theorem terms_code : Have C (fun i => (layout (C i).input).terms) := headerNumber_code (Have.const 1)
theorem dimension_code : Have C (fun i => (layout (C i).input).dimension) := headerNumber_code (Have.const 2)
theorem cells_code : Have C (fun i => (layout (C i).input).cells) := headerNumber_code (Have.const 3)
theorem pointWidth_code : Have C (fun i => (layout (C i).input).digitWidth) := headerNumber_code (Have.const 4)
theorem pointsStart_code : Have C (fun i => pointsStart (C i).input) := headerEnd_code (Have.const 5)

theorem rowsStart_code : Have C (fun i => rowsStart (C i).input) :=
  pointsStart_code.add (cells_code.mul (dimension_code.mul pointWidth_code))

theorem pointAt_code (hr : Have C r) (hj : Have C j) :
    Have C (fun i => pointAt (C i).input (r i) (j i)) :=
  numeral_code (pointsStart_code.add ((hr.mul (dimension_code.mul pointWidth_code)).add
    (hj.mul pointWidth_code))) pointWidth_code wordCap_code

theorem pointAt_eq (s : Bits) (r j : ℕ) (h : (layout s).digitWidth ≤ (s.length+2).size) :
    pointAt s r j = pointValue (layout s) (s.drop (pointsStart s)) r j := by
  rw [pointAt,numeral_eq _ _ _ _ (wordCap_fits s _ h),pointValue,access_value,access_value,
    List.drop_drop,Nat.add_comm (pointOffset (layout s) r j)]

theorem pointAt_le (s : Bits) (r j : ℕ) : pointAt s r j ≤ wordCap s := numeral_le ..

theorem payload_of_headers (s : Bits) (h : pointsStart s ≤ s.length) :
    (readLayout s).2.unread = s.drop (pointsStart s) := by
  have eq := (headersRead_exact s (layout s) (s.drop (pointsStart s))).mp
    ((headers_at s).trans (if_pos h))
  conv_lhs => rw [eq]
  simp [readLayout,headers,readHeader,header,readUnary_correct,List.append_assoc]

theorem header_bound_le (s : Bits) : (layout s).bound ≤ s.length :=
  (unaryCount_le s 0).trans (Nat.sub_le ..)

theorem header_cells_le (s : Bits) : (layout s).cells ≤ s.length :=
  (unaryCount_le s (headerEnd s 3)).trans (Nat.sub_le ..)

theorem pointWidth_fits (s : Bits) (h : (layout s).digitWidth = pointWidth (layout s).cells) :
    (layout s).digitWidth ≤ (s.length+2).size := by
  rw [h,pointWidth]
  simp only [CircuitRun.binarySize_spec,max_le_iff]
  exact ⟨Nat.size_pos.mpr (by omega),Nat.size_le_size ((header_cells_le s).trans (by omega))⟩

end Grid.Register.RGuard
