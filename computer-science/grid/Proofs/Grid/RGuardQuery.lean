import Grid.RGuardValid

/-! Validated row and sign positions expose exactly the same fields
as the original BookTape reader, even with repeated references. -/
namespace Grid.Register.RGuard

open RectReader BookTape ScanDigits
open Physical.Static (Limit)
open Scan (Side)
variable {ι : Type} {C : Context ι} {r j : ι → ℕ}

def rowStartAt (s : Bits) (l : Limit) (r : ℕ) :=
  rowsEnd s (layout s).bound (layout s).cells l r (rowsStart s)

def sideStartAt (s : Bits) (l : Limit) (r : ℕ) : Side → ℕ
  | .pos => tagEnd s true (rowStartAt s l r)
  | .neg => sideEnd s (layout s).bound (layout s).cells false (tagEnd s true (rowStartAt s l r))

def lengthQuery (s : Bits) (l : Limit) (r : ℕ) (u : Side) :=
  sideLength s (layout s).bound (match u with | .pos => false | .neg => true) (sideStartAt s l r u)

def refStartAt (s : Bits) (l : Limit) (r : ℕ) (u : Side) :=
  tagEnd s (match u with | .pos => false | .neg => true) (sideStartAt s l r u) + refsWidth (layout s).bound

def numberQuery (s : Bits) (l : Limit) (r : ℕ) (u : Side) (j : ℕ) :=
  let w := refsWidth (layout s).bound
  valueAt s (refStartAt s l r u + j*w) w

theorem rowStartAt_code (l : Limit) (hr : Have C r) :
    Have C (fun i => rowStartAt (C i).input l (r i)) :=
  rowsEnd_code l bound_code cells_code hr rowsStart_code

theorem sideStartAt_code (l : Limit) (hr : Have C r) (u : Side) :
    Have C (fun i => sideStartAt (C i).input l (r i) u) := by
  have h := tagEnd_code (rowStartAt_code l hr) (Test.const true)
  cases u with
  | pos => exact h
  | neg => exact sideEnd_code bound_code cells_code (Test.const false) h

theorem lengthQuery_code (l : Limit) (hr : Have C r) (u : Side) :
    Have C (fun i => lengthQuery (C i).input l (r i) u) :=
  sideLength_code bound_code (Test.const _) (sideStartAt_code l hr u)

theorem refStartAt_code (l : Limit) (hr : Have C r) (u : Side) :
    Have C (fun i => refStartAt (C i).input l (r i) u) :=
  (tagEnd_code (sideStartAt_code l hr u) (Test.const _)).add (refsWidth_code bound_code)

theorem numberQuery_code (l : Limit) (hr : Have C r) (u : Side) (hj : Have C j) :
    Have C (fun i => numberQuery (C i).input l (r i) u (j i)) :=
  valueAt_code ((refStartAt_code l hr u).add (hj.mul (refsWidth_code bound_code))) (refsWidth_code bound_code)

theorem cursor_some {s : Bits} {p : ℕ} {v : Bits} (h : cursorView s p = some v) :
    p ≤ s.length ∧ s.drop p = v := by
  unfold cursorView at h
  split at h
  · rename_i hle
    exact ⟨hle,Option.some.inj h⟩
  · contradiction

theorem side_printed {s tail : Bits} {p B m : ℕ} {a : List (Fin m)} {tag : Bool}
    (hB : B ≤ s.length) (ha : a.length ≤ B)
    (hp : cursorView s p = some (sideBits (referenceWidth B) tag a ++ tail)) :
    sideLength s B tag p = a.length ∧
      cursorView s (tagEnd s tag p + refsWidth B) = some (references (referenceWidth B) a ++ tail) := by
  let w := refsWidth B
  let q := tagEnd s tag p
  have hq : cursorView s q = some (encode w a.length ++ (references (referenceWidth B) a ++ tail)) := by
    rw [← tag_at s tag p,hp]
    simp [sideBits,RectReader.takeTag,List.append_assoc,w]
  obtain ⟨hql,hqs⟩ := cursor_some hq
  have hab : a.length < 2^w := ha.trans_lt ((Nat.le_add_right B 2).trans_lt (by
    simp only [w,refsWidth,CircuitRun.binarySize_spec]; exact Nat.lt_size_self _))
  have he := (fixedField_exact w (s.drop q) a.length _).mpr ⟨hab,hqs⟩
  rw [strict_numeral s q w (refsWidth_fits s B hB) hql] at he
  split at he
  · rename_i hf
    obtain ⟨hn,hs⟩ := Prod.ext_iff.mp (Option.some.inj he)
    exact ⟨hn, (if_pos hf).trans (congrArg some hs)⟩
  · contradiction

theorem side_end_printed {s tail : Bits} {p B m : ℕ} {a : List (Fin m)} {tag : Bool}
    (hB : B ≤ s.length) (hm : m ≤ B) (ha : a.length ≤ B)
    (hp : cursorView s p = some (sideBits (referenceWidth B) tag a ++ tail)) :
    cursorView s (sideEnd s B m tag p) = some tail := by
  have H := side_at s B m p tag hB
  rw [hp,Option.some_bind,(sideRead_exact hm tag _ _ _).mpr ⟨a,rfl,ha,rfl⟩] at H
  cases E : cursorView s (sideEnd s B m tag p) with
  | none => rw [E] at H; contradiction
  | some t =>
    rw [E] at H
    exact congrArg some (congrArg Prod.snd (Option.some.inj H).symm)

private theorem tape_append {m : ℕ} (w : ℕ) (a b : List (RawRow m)) :
    rowTape w (a++b) = rowTape w a ++ rowTape w b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [ih,List.append_assoc]

private theorem header_facts (s : Bits) (h : Layout) (v : Bits) (he : headersRead s = some (h,v)) :
    pointsStart s ≤ s.length ∧ layout s = h ∧ s.drop (pointsStart s) = v := by
  rw [headers_at] at he
  by_cases ok : headerEnd s 5 ≤ s.length
  · rw [if_pos ok] at he
    obtain ⟨hl,ht⟩ := Prod.ext_iff.mp (Option.some.inj he)
    exact ⟨ok,hl,ht⟩
  · rw [if_neg ok] at he
    contradiction

theorem printed_header {l : Limit} (P : Presentation l.policy) :
    pointsStart P.bits ≤ P.bits.length ∧ layout P.bits = P.layout ∧
    P.bits.drop (pointsStart P.bits) = pointBits P.cells P.points ++ rowTape (referenceWidth P.bound) P.rows := by
  apply header_facts P.bits P.layout _
  apply (headersRead_exact P.bits P.layout _).mpr
  simp [Presentation.bits,Presentation.layout,tape,List.append_assoc]

theorem printed_rows {l : Limit} (P : Presentation l.policy) (r : ℕ) (hr : r ≤ P.rows.length) :
    cursorView P.bits (rowStartAt P.bits l r) = some (rowTape (referenceWidth P.bound) (P.rows.drop r)) := by
  obtain ⟨hq,he,ht⟩ := printed_header P
  have hstart : cursorView P.bits (rowsStart P.bits) = some (rowTape (referenceWidth P.bound) P.rows) := by
    rw [rowsStart,he,← skip_at _ _ _ hq,ht]
    apply (skipFixed_exact ..).mpr
    exact ⟨pointBits P.cells P.points,pointBits_length ..,rfl⟩
  simp only [rowStartAt,he,Presentation.layout]
  rw [← rows_at _ _ _ _ _ _ ((by simpa only [he,Presentation.layout] using header_bound_le P.bits) : P.bound ≤ P.bits.length),hstart,Option.some_bind]
  apply (rowsRead_exact P.cellBound ..).mpr
  refine ⟨P.rows.take r,by simp [List.length_take,min_eq_left hr],
    fun a ha => P.rowSpec a (List.mem_of_mem_take ha),?_⟩
  rw [← tape_append,List.take_append_drop]

theorem printed_side {l : Limit} (P : Presentation l.policy) (r : Fin P.rows.length) (u : Side) :
    let a := selected (P.rows.get r) u
    let rs := rowTape (referenceWidth P.bound) (P.rows.drop (r.val+1))
    lengthQuery P.bits l r.val u = a.length ∧
      cursorView P.bits (refStartAt P.bits l r.val u) = some (references (referenceWidth P.bound) a ++
        sideTail (referenceWidth P.bound) (P.rows.get r) rs u) := by
  have hp := (printed_header P).2.1
  have hB : P.bound ≤ P.bits.length := by simpa only [hp,Presentation.layout] using header_bound_le P.bits
  have hr := printed_rows P r.val r.isLt.le
  rw [drop_row P.rows r,rowTape_cons] at hr
  let q := tagEnd P.bits true (rowStartAt P.bits l r.val)
  have hq := tag_at P.bits true (rowStartAt P.bits l r.val)
  rw [hr] at hq
  simp [BookTape.rowBits,RectReader.takeTag,List.append_assoc] at hq
  have hq' := hq.symm
  have hk := P.rowSpec _ (List.get_mem .. : P.rows.get r ∈ P.rows)
  cases u with
  | pos =>
    simpa [lengthQuery,refStartAt,sideStartAt,selected,sideTail,hp,Presentation.layout,q] using
      (side_printed (tag:=false) hB hk.1 hq')
  | neg =>
    have he := side_end_printed (tag:=false) hB P.cellBound hk.1 hq'
    simpa [lengthQuery,refStartAt,sideStartAt,selected,sideTail,hp,Presentation.layout,q] using
      (side_printed (tag:=true) hB hk.2.1 he)

end Grid.Register.RGuard
