import Grid.RGuardNumeral

/-! Cursor states are offsets into the original input. The one extra
state represents rejection and is absorbing under every advancing scan. -/
namespace Grid.Register.RGuard

open RectReader
variable {ι : Type} {C : Context ι} {p n : ι → ℕ} {a : ι → Bool}

def cursorView (s : Bits) (p : ℕ) : Option Bits :=
  if p ≤ s.length then some (s.drop p) else none

def tagEnd (s : Bits) (tag : Bool) (p : ℕ) :=
  if p < s.length ∧ bit s p = tag then p+1 else s.length+1

theorem cursor_invalid (s : Bits) : cursorView s (s.length+1) = none := by
  simp [cursorView]

theorem tagEnd_le (s : Bits) (tag : Bool) (p : ℕ) : tagEnd s tag p ≤ s.length+1 := by
  simp only [tagEnd]; split <;> omega

theorem tagEnd_code (hp : Have C p) (ha : Test C a) :
    Have C (fun i => tagEnd (C i).input (a i) (p i)) := by
  apply (((hp.lt Have.length).and (hp.input.nat.eq ha.nat)).branch
    (hp.add (Have.const 1)) (Have.length.add (Have.const 1))).congr
  intro i
  cases h1 : bit (C i).input (p i) <;> cases h2 : a i <;> simp [tagEnd,h1,h2]

private theorem drop_at (s : Bits) (p : ℕ) (h : p < s.length) :
    s.drop p = s.get ⟨p,h⟩ :: s.drop (p+1) := by
  induction p generalizing s with
  | zero => cases s with
    | nil => simp at h
    | cons b s => rfl
  | succ p ih => cases s with
    | nil => simp at h
    | cons b s => exact ih s (by simpa using h)

theorem tag_at (s : Bits) (tag : Bool) (p : ℕ) :
    (cursorView s p).bind (takeTag tag) = cursorView s (tagEnd s tag p) := by
  by_cases hp : p < s.length
  · have hh := drop_at s p hp
    have hb : bit s p = s.get ⟨p,hp⟩ := by simp [bit,List.get?_eq_get hp]
    rw [cursorView,if_pos hp.le,tagEnd,Option.bind]
    rw [hh]
    by_cases h : s.get ⟨p,hp⟩ = tag
    · simp [takeTag,cursorView,h,hb,hp,show p+1 ≤ s.length by omega]
    · have h' : tag ≠ s.get ⟨p,hp⟩ := fun e => h e.symm
      simp [takeTag,cursorView,h,h',hb]
  · by_cases he : p ≤ s.length
    · have eq : p = s.length := by omega
      simp [eq,cursorView,tagEnd,takeTag]
    · simp [cursorView,he,tagEnd,hp]

def advance (f : ℕ → ℕ) (p : ℕ) (n : ℕ) : ℕ := iterate (fun _ a => f a) p n

def repeatRead (f : Bits → Option Bits) (n : ℕ) (s : Bits) : Option Bits :=
  match n with
  | 0 => some s
  | k+1 => (f s).bind (repeatRead f k)

theorem advance_first (f : ℕ → ℕ) (p n : ℕ) :
    advance f p (n+1) = advance f (f p) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (advance f p (n+1)) = f (advance f (f p) n)
    rw [ih]

theorem repeat_at (s : Bits) (f : ℕ → ℕ) (read : Bits → Option Bits)
    (h : ∀ p, (cursorView s p).bind read = cursorView s (f p)) (n p : ℕ) :
    (cursorView s p).bind (repeatRead read n) = cursorView s (advance f p n) := by
  induction n generalizing p with
  | zero => change (cursorView s p).bind some = cursorView s p
            cases cursorView s p <;> rfl
  | succ n ih =>
    rw [advance_first,← ih,← h]
    cases cursorView s p <;> rfl

theorem advance_code (hp : Have C p) (hn : Have C n)
    {f : ι → ℕ → ℕ} (hf : ∀ v, Have (frame C n v) (fun z => f z.1 (v z.1 z.2.val)))
    (hle : ∀ i j, f i j ≤ (C i).input.length+1) :
    Have C (fun i => advance (f i) (p i) (n i)) :=
  hn.loop (Have.length.add (Have.const 1)) (fun i => advance (f i) (p i)) hp
    (hf _) (fun i j _ => hle i (advance (f i) (p i) j))

end Grid.Register.RGuard
