import Grid.RGuardQuery
import Grid.RegisterFields

/-! The validated field interface for the fixed register verifier. -/
namespace Grid.Register.RGuard

open RectReader BookTape ScanDigits
open Physical.Direct Physical.Static
open Scan (Side)
variable {ι : Type} {C : Context ι} {l : Limit}

private theorem printed_sizes (P : Presentation l.policy) : sizes P.bits = P.layout :=
  (sizes_of_headers P.bits (printed_header P).1).trans (printed_header P).2.1

private theorem printed_length (P : Presentation l.policy) (r : Fin P.rows.length) (u : Side) :
    lengthAt P.bits (some r.val) u = (selected (P.rows.get r) u).length := by
  have h (a) (ha : a ∈ P.rows) : a.1.length ≤ P.bound ∧ a.2.length ≤ P.bound :=
    ⟨(P.rowSpec a ha).1,(P.rowSpec a ha).2.1⟩
  have H := openSign_spec P.bound P.cells P.points P.rows r u h
  simp [lengthAt,readSignLength,Presentation.bits,H]

private theorem length_eq (s : Bits) (hv : RectReader.valid l.policy s = true)
    (r : ℕ) (hr : r < (sizes s).terms) (u : Side) : lengthQuery s l r u = lengthAt s (some r) u := by
  obtain ⟨P,rfl⟩ := (valid_exact l.policy s).mp hv
  rw [printed_sizes] at hr
  exact ((printed_side P ⟨r,hr⟩ u).1).trans (printed_length P ⟨r,hr⟩ u).symm

private theorem printed_number (P : Presentation l.policy) (r : Fin P.rows.length) (u : Side)
    (j : Fin (selected (P.rows.get r) u).length) :
    numberQuery P.bits l r.val u j.val = ((selected (P.rows.get r) u).get j).val := by
  let w := refsWidth P.bound
  let a := selected (P.rows.get r) u
  let p := refStartAt P.bits l r.val u
  let tail := sideTail w (P.rows.get r) (rowTape w (P.rows.drop (r.val+1))) u
  have hB : P.bound ≤ P.bits.length := by
    simpa only [(printed_header P).2.1,Presentation.layout] using header_bound_le P.bits
  have hw : w ≤ (P.bits.length+2).size := refsWidth_fits P.bits P.bound hB
  have hfield : j.val*w+w ≤ (references w a).length := by
    rw [references_length, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)
  have he : P.bits.drop p = references w a ++ tail := by
    simpa only [p,a,tail,w,refsWidth_eq] using (cursor_some (printed_side P r u).2).2
  rw [numberQuery,(printed_header P).2.1]
  change numeral P.bits (p+j.val*w) w (wordCap P.bits) = (a.get j).val
  rw [numeral_eq _ _ _ _ (wordCap_fits _ _ hw),access_value, ← Nat.add_comm (j.val*w) p,
    ← List.drop_drop, he,List.drop_append_of_le_length (by omega : j.val*w ≤ (references w a).length),
    List.take_append_of_le_length (by rw [List.length_drop]; omega),reference_field,decode_encode]
  have hsize : P.bound+2 < 2^w := by simpa only [w,refsWidth,CircuitRun.binarySize_spec] using Nat.lt_size_self (P.bound+2)
  exact (a.get j).isLt.trans_le (P.cellBound.trans ((Nat.le_add_right P.bound 2).trans hsize.le))

private theorem number_eq (s : Bits) (hv : RectReader.valid l.policy s = true)
    (r : ℕ) (hr : r < (sizes s).terms) (u : Side) (j : ℕ) (hj : j < lengthAt s (some r) u) :
    numberQuery s l r u j = numberAt s (some r) u j := by
  obtain ⟨P,rfl⟩ := (valid_exact l.policy s).mp hv
  rw [printed_sizes] at hr
  let i : Fin P.rows.length := ⟨r,hr⟩
  have ht := printed_length P i u
  change lengthAt P.bits (some r) u = _ at ht
  rw [ht] at hj
  let k : Fin (selected (P.rows.get i) u).length := ⟨j,hj⟩
  have h (a) (ha : a ∈ P.rows) : a.1.length ≤ P.bound ∧ a.2.length ≤ P.bound :=
    ⟨(P.rowSpec a ha).1,(P.rowSpec a ha).2.1⟩
  have E := readRef_spec P.bound P.cells P.points P.rows i u k h P.cellBound
  refine (printed_number P i u k).trans ?_
  simp [numberAt,Presentation.bits,show i.val = r from rfl,show k.val = j from rfl] at E ⊢
  rw [E]
  rfl

private theorem valid_header (s : Bits) (hv : RectReader.valid l.policy s = true) :
    pointsStart s ≤ s.length ∧ (layout s).digitWidth = pointWidth (layout s).cells := by
  rw [valid_eq] at hv
  simp only [validScan,Bool.and_eq_true,decide_eq_true_eq,headerOK] at hv
  exact ⟨hv.1.1.1.1,hv.1.1.1.2.2.2.2.2.2⟩

private theorem coord_eq (x : Document l) (r : Fin x.m) (j : Fin x.d) :
    pointAt x.bits r.val j.val = x.coordinate r j := by
  obtain ⟨hh,hw⟩ := valid_header x.bits x.valid
  have hs : sizes x.bits = layout x.bits := sizes_of_headers x.bits hh
  rw [pointAt_eq _ _ _ (pointWidth_fits _ hw)]
  simp only [Document.coordinate,payload_of_headers _ hh,pointValue,coordinate,offset,pointOffset]
  change (access (x.bits.drop (pointsStart x.bits)) _ _).value =
    (access (x.bits.drop (pointsStart x.bits)) _ _).value
  have h1 : (sizes x.bits).dimension = (layout x.bits).dimension := congrArg Layout.dimension hs
  have h2 : width x.m = (layout x.bits).digitWidth := by rw [hw,pointWidth_eq]; exact congrArg width (congrArg Layout.cells hs)
  simp only [h1,h2]

theorem document_sizes (x : Document l) : sizes x.bits = layout x.bits :=
  sizes_of_headers x.bits (valid_header x.bits x.valid).1

theorem fields (l : Limit) : Fields l where
  valid := fun _ => valid_code l
  cells := fun h => cells_code.congr (fun i => by rw [h i]; exact (congrArg Layout.cells (document_sizes _)).symm)
  terms := fun h => terms_code.congr (fun i => by rw [h i]; exact (congrArg Layout.terms (document_sizes _)).symm)
  dimension := fun h => dimension_code.congr (fun i => by rw [h i]; exact (congrArg Layout.dimension (document_sizes _)).symm)
  length := fun {_ _ x} h r hr u => (lengthQuery_code l hr u).congr (fun i => by
    rw [h i]; exact length_eq _ (x i).valid _ (r i).isLt u)
  number := fun {_ _ x} h r hr u j hj hlt => (numberQuery_code l hr u hj).congr (fun i => by
    rw [h i]; exact number_eq _ (x i).valid _ (r i).isLt u _ (hlt i))
  coord := fun h r hr j hj => (pointAt_code hr hj).congr (fun i => by
    rw [h i]; exact coord_eq _ _ _)

end Grid.Register.RGuard
