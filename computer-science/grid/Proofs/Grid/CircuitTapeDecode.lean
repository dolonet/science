import Grid.CircuitTapeSigned

/-! Decoder for the common ordinary-bit stream. Successful parsing of a
writer output recovers the original row length and list of terms. -/
namespace Grid.Complexity.Stream
open Grid.ScanDigits

def putOnes {σ : Type} (put : Put σ) : ℕ → σ → σ
  | 0, s => s
  | j + 1, s => putOnes put j (put s true)

theorem putOnes_spec {σ : Type} (put : Put σ) (w : ℕ) (s : σ) :
    putOnes put w s = (List.replicate w true).foldl put s := by
  induction w generalizing s with
  | zero => rfl
  | succ w ih => simp [putOnes, ih]

def putHeader {σ : Type} (put : Put σ) (cells w : ℕ) (s : σ) : σ :=
  writeDigits put cells w (put (putOnes put w s) false)

theorem putHeader_spec {σ : Type} (put : Put σ) (cells w : ℕ) (s : σ) :
    putHeader put cells w s = (rowHeader cells w).foldl put s := by
  simp [putHeader, putOnes_spec, writeDigits_spec, rowHeader, unary, List.foldl_append]

def readTermAux (w : ℕ) : ℕ → List Bool → Option (RawTerm × List Bool)
  | _, false :: rest => some ([], rest)
  | j + 1, true :: sign :: rest =>
    let a := decode (rest.take w)
    (readTermAux w j (rest.drop w)).map (fun (t, l) => ((sign,a) :: t, l))
  | _, _ => none

def readTerm (w : ℕ) (l : List Bool) : Option (RawTerm × List Bool) :=
  readTermAux w l.length l

theorem readTermAux_spec (w : ℕ) (t : RawTerm) (tail : List Bool) (fuel : ℕ)
    (hf : t.length ≤ fuel) (h : ∀ a ∈ t, a.2 < 2 ^ w) :
    readTermAux w fuel (termBits w t ++ tail) = some (t, tail) := by
  induction t generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons a t ih =>
    cases fuel with
    | zero => simp at hf
    | succ j =>
      obtain ⟨sg, v⟩ := a
      have hv : v < 2 ^ w := h (sg,v) (by simp)
      have ht := ih j (Nat.le_of_succ_le_succ hf) (fun a ha => h a (by simp [ha]))
      have hshape : termBits w ((sg, v) :: t) ++ tail =
          true :: sg :: (encode w v ++ (termBits w t ++ tail)) := by
        simp [termBits, literalBits, List.append_assoc]
      rw [hshape, readTermAux]
      have hlen : (encode w v).length = w := encode_length ..
      have htake : (List.take w (encode w v ++ (termBits w t ++ tail))) = encode w v := by
        have hw : w ≤ (encode w v).length := by omega
        rw [List.take_append_of_le_length hw]
        simpa only [hlen] using (List.take_length (encode w v))
      have hdrop : (List.drop w (encode w v ++ (termBits w t ++ tail))) =
          termBits w t ++ tail := by
        simpa only [hlen] using (List.drop_left (l₁ := encode w v) (l₂ := termBits w t ++ tail))
      rw [htake, hdrop, decode_encode hv, ht]
      rfl

theorem readTerm_spec (w : ℕ) (t : RawTerm) (tail : List Bool)
    (h : ∀ a ∈ t, a.2 < 2 ^ w) :
    readTerm w (termBits w t ++ tail) = some (t, tail) := by
  apply readTermAux_spec _ _ _ _ _ h
  rw [List.length_append, term_length]
  have hw := Nat.mul_le_mul_left t.length (show 1 ≤ w + 2 by omega)
  rw [Nat.mul_one] at hw
  omega

def readTerms (w : ℕ) : ℕ → List Bool → Option (List RawTerm)
  | _, [] => some []
  | 0, _ => none
  | j + 1, l => (readTerm w l).bind fun (t, rest) =>
      (readTerms w j rest).map (t :: ·)

theorem readTerms_spec (w : ℕ) (ts : List RawTerm) (fuel : ℕ) (hf : ts.length ≤ fuel)
    (h : ∀ t ∈ ts, ∀ a ∈ t, a.2 < 2 ^ w) :
    readTerms w fuel (ts.bind (termBits w)) = some ts := by
  induction ts generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons t ts ih =>
    cases fuel with
    | zero => simp at hf
    | succ j =>
      have hterm := readTerm_spec w t (ts.bind (termBits w)) (h t (by simp))
      have htail := ih j (Nat.le_of_succ_le_succ hf) (fun u hu => h u (by simp [hu]))
      have hstep (l : List Bool) (hne : l ≠ []) :
          readTerms w (j+1) l =
            (readTerm w l).bind (fun (t,rest) => (readTerms w j rest).map (t :: ·)) := by
        cases l <;> simp_all [readTerms]
      rw [List.cons_bind, hstep, hterm]
      · simp [htail]
      · intro he
        have hb : 0 < (termBits w t).length := by rw [term_length]; exact Nat.succ_pos _
        have hbad : (termBits w t).length + (ts.bind (termBits w)).length = 0 := by
          rw [← List.length_append, he]
          rfl
        omega

theorem term_count_bound (w : ℕ) (ts : List RawTerm) :
    ts.length ≤ (ts.bind (termBits w)).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.cons_bind, List.length_append, List.length_cons]
    have hb : 1 ≤ (termBits w t).length := by rw [term_length]; exact Nat.succ_pos _
    simpa [Nat.add_comm] using Nat.add_le_add hb ih

def decodeStream (bits : List Bool) : Option (ℕ × List Row.Cube) :=
  let (w, rest) := readUnary bits 0
  let n := decode (rest.take w)
  let body := rest.drop w
  (readTerms w body.length body).map (fun l => (n, l.map RawTerm.cube))

theorem decodeStream_spec (cells w : ℕ) (xs : List Record) (hn : cells < 2 ^ w)
    (hstack : ∀ r ∈ xs, fitsStack w r) :
    decodeStream (streamBits cells w xs) = some (cells, tape xs) := by
  let ts := xs.bind rawRecord
  have ht : ∀ t ∈ ts, ∀ a ∈ t, a.2 < 2 ^ w := by
    intro t ht a ha
    obtain ⟨r, hr, htr⟩ := List.mem_bind.mp ht
    exact record_addresses r (hstack r hr) t htr a ha
  have hbits : xs.bind (recordBits w) = ts.bind (termBits w) := by
    exact (List.bind_assoc ..).symm
  have hlen := encode_length w cells
  have h := readTerms_spec w ts _ (term_count_bound w ts) ht
  have hw : w ≤ (encode w cells).length := by omega
  unfold decodeStream streamBits rowHeader
  rw [List.append_assoc, readUnary_correct, zero_add]
  dsimp only
  have htake : ((encode w cells ++ xs.bind (recordBits w)).take w) = encode w cells := by
    rw [List.take_append_of_le_length hw]
    simpa only [hlen] using (List.take_length (encode w cells))
  have hdrop : ((encode w cells ++ xs.bind (recordBits w)).drop w) = xs.bind (recordBits w) := by
    simpa only [hlen] using (List.drop_left (l₁ := encode w cells) (l₂ := xs.bind (recordBits w)))
  rw [htake, hdrop, decode_encode hn, hbits, h]
  simp [ts, records_cube]

end Grid.Complexity.Stream
