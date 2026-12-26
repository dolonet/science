import Grid.RGuardLoops

/-! Read a single fixed-width word. Both the loop count and the
accumulator are bounded even when the input ends in the field. -/
namespace Grid.Register.RGuard

open ScanDigits RectReader
variable {ι : Type} {C : Context ι} {p w b : ι → ℕ}

def numeral (s : Bits) (p w cap : ℕ) : ℕ :=
  iterate (fun j a => min cap (shiftBit a (bit s (p+j)))) 0 (min w (s.length-p))

theorem numeral_le (s : Bits) (p w cap : ℕ) : numeral s p w cap ≤ cap := by
  unfold numeral
  cases min w (s.length-p) with
  | zero => exact Nat.zero_le _
  | succ k => exact min_le_left ..

private theorem decode_next (s : Bits) (j : ℕ) (h : j < s.length) :
    decode (s.take (j+1)) = shiftBit (decode (s.take j)) (bit s j) := by
  have he : s.take (j+1) = s.take j ++ [s.get ⟨j,h⟩] := by
    conv_lhs => rw [← List.take_append_drop j (s.take (j+1))]
    rw [List.drop_take_succ_eq_cons_get s ⟨j,h⟩, List.take_take, min_eq_left (by omega : j ≤ j+1)]
  rw [he]
  simp [decode,List.foldl_append,bit,List.get?_eq_get h]

theorem numeral_eq (s : Bits) (p w cap : ℕ) (h : 2^w ≤ cap) :
    numeral s p w cap = (access s p w).value := by
  let t := s.drop p
  have hl : t.length = s.length-p := List.length_drop p s
  have eq (k : ℕ) (hk : k ≤ w) (ht : k ≤ t.length) :
      iterate (fun j a => min cap (shiftBit a (bit s (p+j)))) 0 k = decode (t.take k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate,ih (by omega) (by omega),← bit_drop s p k,← decode_next t k (by omega)]
      apply min_eq_right
      have hd := (word_roundtrip (t.take (k+1))).2
      rw [List.length_take,min_eq_left ht] at hd
      exact hd.le.trans ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk).trans h)
  unfold numeral
  rw [eq _ (min_le_left ..) (by rw [hl]; exact min_le_right ..),access_value]
  rw [← hl]
  by_cases hw : w ≤ t.length
  · rw [min_eq_left hw]
  · rw [min_eq_right (by omega)]
    rw [List.take_length,List.take_length_le (by omega : t.length ≤ w)]

theorem numeral_code (hp : Have C p) (hw : Have C w) (hc : Have C b) :
    Have C (fun i => numeral (C i).input (p i) (w i) (b i)) := by
  let n (i : ι) := min (w i) ((C i).input.length - p i)
  let v (i : ι) := iterate (fun j a => min (b i) (shiftBit a (bit (C i).input (p i+j)))) 0
  have ha := current C n v
  have hj := counter C n v
  have hb := hc.inFrame n v
  have hd := ((hp.inFrame n v).add hj).input.nat
  exact (hw.min (Have.length.sub hp)).loop hc v (Have.const 0)
    ((hb.min ((ha.add ha).add hd)).congr (by intro i; simp [frame,Store.push,v,iterate,shiftBit,two_mul]))
    (fun i j _ => min_le_left ..)

def wordCap (s : Bits) := 2*(s.length+2)

theorem wordCap_code : Have C (fun i => wordCap (C i).input) :=
  (Have.const 2).mul (Have.length.add (Have.const 2))

private theorem pow_size_le (N : ℕ) (h : 0 < N) : 2^N.size ≤ 2*N := by
  have hs : 0 < N.size := Nat.size_pos.mpr h
  have he : N.size-1+1 = N.size := by omega
  have hb : 2^(N.size-1) ≤ N := by
    by_contra hn
    have H := Nat.size_le.mpr (show N < 2^(N.size-1) from by omega)
    omega
  rw [← he,pow_succ]
  omega

theorem wordCap_fits (s : Bits) (w : ℕ) (h : w ≤ (s.length+2).size) :
    2^w ≤ wordCap s :=
  (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h).trans (pow_size_le _ (by omega))

theorem strict_numeral (s : Bits) (p w : ℕ) (h : w ≤ (s.length+2).size) (hp : p ≤ s.length) :
    fixedField w (s.drop p) =
      if p+w ≤ s.length then some (numeral s p w (wordCap s),s.drop (p+w)) else none := by
  rw [numeral_eq s p w _ (wordCap_fits s w h)]
  simp only [fixedField,(Cursor.read_spec w ⟨s.drop p,0⟩ 0).1,
    (Cursor.read_spec w ⟨s.drop p,0⟩ 0).2, (Cursor.skip_spec w ⟨s.drop p,0⟩).1,
    (Cursor.skip_spec w ⟨s.drop p,0⟩).2,zero_add,access_value,decode,List.length_drop,
    List.drop_drop,min_eq_left_iff]
  by_cases hw : p+w ≤ s.length
  · rw [if_pos (by omega : w ≤ s.length-p),if_pos hw,Nat.add_comm w p]
  · rw [if_neg (by omega : ¬ w ≤ s.length-p),if_neg hw]

end Grid.Register.RGuard
