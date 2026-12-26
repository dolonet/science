import Grid.RGuardCursor

/-! Read signed sides by their physical tags and field positions.
Every reference occupies one checked fixed-width word. -/
namespace Grid.Register.RGuard

open RectReader
variable {ι : Type} {C : Context ι} {p n m b w : ι → ℕ} {a : ι → Bool}

def valueAt (s : Bits) (p w : ℕ) := numeral s p w (wordCap s)

def refEnd (s : Bits) (w m p : ℕ) :=
  if p+w ≤ s.length ∧ valueAt s p w < m then p+w else s.length+1

def refsEnd (s : Bits) (w m n p : ℕ) := advance (refEnd s w m) p n

def sideLength (s : Bits) (B : ℕ) (tag : Bool) (p : ℕ) : ℕ :=
  valueAt s (tagEnd s tag p) (refsWidth B)

def sideEnd (s : Bits) (B m : ℕ) (tag : Bool) (p : ℕ) : ℕ :=
  let q := tagEnd s tag p
  let w := refsWidth B
  let n := sideLength s B tag p
  if q+w ≤ s.length ∧ n ≤ B then refsEnd s w m n (q+w) else s.length+1

theorem valueAt_code (hp : Have C p) (hw : Have C w) :
    Have C (fun i => valueAt (C i).input (p i) (w i)) := numeral_code hp hw wordCap_code

theorem refsWidth_code (hb : Have C b) : Have C (fun i => refsWidth (b i)) :=
  (hb.add (Have.const 2)).digits

theorem refsWidth_fits (s : Bits) (B : ℕ) (h : B ≤ s.length) :
    refsWidth B ≤ (s.length+2).size := by
  simp [refsWidth, Nat.size_le_size (show B+2 ≤ s.length+2 by omega)]

theorem refEnd_le (s : Bits) (w m p : ℕ) : refEnd s w m p ≤ s.length+1 := by
  simp only [refEnd]; split <;> omega

theorem refsEnd_le (s : Bits) (w m n p : ℕ) (h : p ≤ s.length+1) :
    refsEnd s w m n p ≤ s.length+1 := by
  cases n with
  | zero => exact h
  | succ n => exact refEnd_le s w m (refsEnd s w m n p)

theorem sideEnd_le (s : Bits) (B m : ℕ) (tag : Bool) (p : ℕ) :
    sideEnd s B m tag p ≤ s.length+1 := by
  simp only [sideEnd]; split
  · rename_i h; apply refsEnd_le; omega
  · omega

theorem refEnd_code (hw : Have C w) (hm : Have C m) (hp : Have C p) :
    Have C (fun i => refEnd (C i).input (w i) (m i) (p i)) := by
  have hq := hp.add hw
  apply (((hq.le Have.length).and ((valueAt_code hp hw).lt hm)).branch hq
    (Have.length.add (Have.const 1))).congr
  intro i
  simp [refEnd]

theorem refsEnd_code (hw : Have C w) (hm : Have C m) (hn : Have C n) (hp : Have C p) :
    Have C (fun i => refsEnd (C i).input (w i) (m i) (n i) (p i)) :=
  advance_code hp hn (fun v => refEnd_code (hw.inFrame n v) (hm.inFrame n v) (current C n v))
    (fun i q => refEnd_le (C i).input (w i) (m i) q)

theorem sideLength_code (hb : Have C b) (ha : Test C a) (hp : Have C p) :
    Have C (fun i => sideLength (C i).input (b i) (a i) (p i)) :=
  valueAt_code (tagEnd_code hp ha) (refsWidth_code hb)

theorem sideEnd_code (hb : Have C b) (hm : Have C m) (ha : Test C a) (hp : Have C p) :
    Have C (fun i => sideEnd (C i).input (b i) (m i) (a i) (p i)) := by
  have hw := refsWidth_code hb
  have hq := (tagEnd_code hp ha).add hw
  have hn := sideLength_code hb ha hp
  apply (((hq.le Have.length).and (hn.le hb)).branch (refsEnd_code hw hm hn hq)
    (Have.length.add (Have.const 1))).congr
  intro i
  simp [sideEnd]

def oneRef (w m : ℕ) (s : Bits) : Option Bits := do
  let (k,t) ← fixedField w s
  if k < m then some t else none

theorem ref_at (s : Bits) (w m p : ℕ) (hw : w ≤ (s.length+2).size) :
    (cursorView s p).bind (oneRef w m) = cursorView s (refEnd s w m p) := by
  by_cases hp : p ≤ s.length
  · have hs : cursorView s p = some (s.drop p) := if_pos hp
    rw [hs]
    change (fixedField w (s.drop p)).bind (fun x => if x.1 < m then some x.2 else none) = _
    rw [strict_numeral s p w hw hp]
    by_cases h : p+w ≤ s.length
    · rw [if_pos h]
      change (if valueAt s p w < m then some (s.drop (p+w)) else none) = _
      by_cases hm : valueAt s p w < m
      · have he : refEnd s w m p = p+w := if_pos ⟨h,hm⟩
        rw [if_pos hm,he,cursorView,if_pos h]
      · have he : refEnd s w m p = s.length+1 := if_neg (by
          rintro ⟨_,hk⟩; exact hm hk)
        rw [if_neg hm,he,cursor_invalid]
    · have he : refEnd s w m p = s.length+1 := if_neg (by
        rintro ⟨hk,_⟩; exact h hk)
      rw [if_neg h,he,cursor_invalid]; rfl
  · have hh : ¬ p+w ≤ s.length := by omega
    have he : refEnd s w m p = s.length+1 := if_neg (by
      rintro ⟨hk,_⟩; exact hh hk)
    have hs : cursorView s p = none := if_neg hp
    rw [hs,he,cursor_invalid]; rfl

private theorem refs_repeat (w m n : ℕ) (s : Bits) :
    refsRead w m n s = repeatRead (oneRef w m) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [refsRead,repeatRead,oneRef,Bind.bind,ih]
    cases fixedField w s with
    | none => rfl
    | some a => dsimp only [Option.bind]; split <;> rfl

theorem refs_at (s : Bits) (w m n p : ℕ) (hw : w ≤ (s.length+2).size) :
    (cursorView s p).bind (refsRead w m n) = cursorView s (refsEnd s w m n p) := by
  simp only [refs_repeat]
  exact repeat_at s (refEnd s w m) (oneRef w m) (fun q => ref_at s w m q hw) n p

theorem side_at (s : Bits) (B m p : ℕ) (tag : Bool) (hB : B ≤ s.length) :
    (cursorView s p).bind (sideRead B m tag) =
      (cursorView s (sideEnd s B m tag p)).map (fun t => (sideLength s B tag p,t)) := by
  let q := tagEnd s tag p
  let w := refsWidth B
  let n := sideLength s B tag p
  have hwidth := refsWidth_fits s B hB
  have he : (cursorView s p).bind (sideRead B m tag) =
      (cursorView s q).bind (fun v => do
        let (k,t) ← fixedField w v
        if k ≤ B then
          let rest ← refsRead w m k t
          some (k,rest)
        else none) := by
    rw [← tag_at s tag p]
    cases cursorView s p <;> rfl
  rw [he]
  by_cases hq : q ≤ s.length
  · rw [show cursorView s q = some (s.drop q) from if_pos hq]
    simp only [Option.bind]
    rw [strict_numeral s q w hwidth hq]
    have heq : numeral s q w (wordCap s) = n := rfl
    rw [heq]
    by_cases hf : q+w ≤ s.length
    · rw [if_pos hf]
      simp only [Bind.bind,Option.bind]
      by_cases hn : n ≤ B
      · rw [if_pos hn]
        have end_eq : sideEnd s B m tag p = refsEnd s w m n (q+w) := if_pos ⟨hf,hn⟩
        have refs_eq := refs_at s w m n (q+w) hwidth
        rw [show cursorView s (q+w) = some (s.drop (q+w)) from if_pos hf] at refs_eq
        change refsRead w m n (s.drop (q+w)) = _ at refs_eq
        rw [refs_eq,end_eq]
        cases cursorView s (refsEnd s w m n (q+w)) <;> rfl
      · have end_eq : sideEnd s B m tag p = s.length+1 := if_neg (by
          rintro ⟨_,hk⟩; exact hn hk)
        rw [if_neg hn,end_eq,cursor_invalid]; rfl
    · have end_eq : sideEnd s B m tag p = s.length+1 := if_neg (by
        rintro ⟨hk,_⟩; exact hf hk)
      rw [if_neg hf,end_eq,cursor_invalid]; rfl
  · have hf : ¬ q+w ≤ s.length := by omega
    have end_eq : sideEnd s B m tag p = s.length+1 := if_neg (by
      rintro ⟨hk,_⟩; exact hf hk)
    rw [show cursorView s q = none from if_neg hq,end_eq,cursor_invalid]; rfl

end Grid.Register.RGuard
