import Grid.RGuardSides
import Grid.RGuardPoints
import Grid.StaticExecFile

/-! Scan records according to the fixed width or sign-count policy.
Only the cursor survives from one record to the next. -/
namespace Grid.Register.RGuard

open RectReader
open Physical.Static (Limit)
variable {ι : Type} {C : Context ι} {p q n b m : ι → ℕ}

theorem policy_code (l : Limit) (hp : Have C p) (hq : Have C q) :
    Test C (fun i => l.policy (p i) (q i)) := by
  cases l with
  | signs a b =>
    apply ((hp.le (Have.const a)).and (hq.le (Have.const b))).congr
    intro i
    simp [Limit.policy, signsAtMost]
  | widthTwo => exact (hp.add hq).le (Have.const 2)
  | widthThree => exact (hp.add hq).le (Have.const 3)
  | any => exact Test.const true

def rowEnd (s : Bits) (B m : ℕ) (l : Limit) (p : ℕ) : ℕ :=
  let q := tagEnd s true p
  let r := sideEnd s B m false q
  if l.policy (sideLength s B false q) (sideLength s B true r) then
    sideEnd s B m true r
  else s.length+1

def rowsEnd (s : Bits) (B m : ℕ) (l : Limit) (n p : ℕ) : ℕ :=
  advance (rowEnd s B m l) p n

theorem rowEnd_le (s : Bits) (B m : ℕ) (l : Limit) (p : ℕ) :
    rowEnd s B m l p ≤ s.length+1 := by
  simp only [rowEnd]; split
  · exact sideEnd_le ..
  · rfl

theorem rowEnd_code (l : Limit) (hb : Have C b) (hm : Have C m) (hp : Have C p) :
    Have C (fun i => rowEnd (C i).input (b i) (m i) l (p i)) := by
  have hq := tagEnd_code hp (Test.const true)
  have hr := sideEnd_code hb hm (Test.const false) hq
  exact (policy_code l (sideLength_code hb (Test.const false) hq)
    (sideLength_code hb (Test.const true) hr)).branch (sideEnd_code hb hm (Test.const true) hr)
      (Have.length.add (Have.const 1))

theorem rowsEnd_code (l : Limit) (hb : Have C b) (hm : Have C m) (hn : Have C n)
    (hp : Have C p) : Have C (fun i => rowsEnd (C i).input (b i) (m i) l (n i) (p i)) :=
  advance_code hp hn (fun v => rowEnd_code l (hb.inFrame n v) (hm.inFrame n v) (current C n v))
    (fun i q => rowEnd_le (C i).input (b i) (m i) l q)

private theorem bind_tag (s : Bits) (tag : Bool) (p : ℕ) (f : Bits → Option α) :
    (cursorView s p).bind (fun v => (takeTag tag v).bind f) =
      (cursorView s (tagEnd s tag p)).bind f := by
  rw [← tag_at s tag p]
  cases cursorView s p <;> rfl

private theorem bind_side (s : Bits) (B m p : ℕ) (tag : Bool) (hB : B ≤ s.length)
    (f : ℕ × Bits → Option α) :
    (cursorView s p).bind (fun v => (sideRead B m tag v).bind f) =
      (cursorView s (sideEnd s B m tag p)).bind (fun v => f (sideLength s B tag p,v)) := by
  have h₁ : ∀ (o : Option Bits), o.bind (fun v => (sideRead B m tag v).bind f) =
      (o.bind (sideRead B m tag)).bind f := by intro o; cases o <;> rfl
  rw [h₁,side_at s B m p tag hB]
  cases cursorView s (sideEnd s B m tag p) <;> rfl

theorem row_at (s : Bits) (B m p : ℕ) (l : Limit) (hB : B ≤ s.length) :
    (cursorView s p).bind (rowRead B m l.policy) = cursorView s (rowEnd s B m l p) := by
  unfold rowRead
  simp only [Bind.bind]
  rw [bind_tag,bind_side s B m _ false hB]
  simp only
  rw [bind_side s B m _ true hB (fun x =>
    if l.policy (sideLength s B false (tagEnd s true p)) x.1 then some x.2 else none)]
  simp only [rowEnd]
  split
  · rename_i h
    try simp only [if_pos h]
    cases cursorView s (sideEnd s B m true (sideEnd s B m false (tagEnd s true p))) <;> rfl
  · rename_i h
    simp only [if_neg h,cursor_invalid]
    cases cursorView s (sideEnd s B m true (sideEnd s B m false (tagEnd s true p))) <;> rfl

private theorem rows_repeat (l : Limit) (B m n : ℕ) (s : Bits) :
    rowsRead B m l.policy n s = repeatRead (rowRead B m l.policy) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [rowsRead,repeatRead,ih]; cases rowRead B m l.policy s <;> rfl

theorem rows_at (s : Bits) (B m n p : ℕ) (l : Limit) (hB : B ≤ s.length) :
    (cursorView s p).bind (rowsRead B m l.policy n) = cursorView s (rowsEnd s B m l n p) := by
  simp only [rows_repeat]
  exact repeat_at s (rowEnd s B m l) (rowRead B m l.policy) (fun q => row_at s B m q l hB) n p

end Grid.Register.RGuard
