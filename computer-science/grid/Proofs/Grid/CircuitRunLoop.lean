import Grid.CircuitRunLayout

/-! The writer's outer loop retains its location and remaining count in
binary words. The additional recursion counter is equal to the numeric
contents of the remaining-count register. -/
namespace Grid.CircuitRun
open Grid.TimeCircuit

structure LoopState (w : ℕ) where
  next : Word w
  remaining : Word w

def advance {w : ℕ} (a : LoopState w) : Option (LoopState w) := do
  let p ← a.next.add (Word.ofNat w 1)
  let r ← a.remaining.sub (Word.ofNat w 1)
  some ⟨p,r⟩

theorem advance_correct {w : ℕ} (a : LoopState w) (hr : 0 < a.remaining.value)
    (h : a.next.value+a.remaining.value < 2^w) :
    advance a =
      some ⟨Word.ofNat w (a.next.value+1), Word.ofNat w (a.remaining.value-1)⟩ := by
  have hw : 1 < 2^w := (Nat.succ_le_of_lt hr).trans_lt a.remaining.fits
  have h₁ : a.next.value+1 < 2^w := (Nat.add_le_add_left hr a.next.value).trans_lt h
  have ha : a.next.value+(Word.ofNat w 1).value < 2^w := by simpa only [Word.ofNat_value hw] using h₁
  have hb : (Word.ofNat w 1).value ≤ a.remaining.value := by simpa only [Word.ofNat_value hw] using hr
  simp only [advance, Bind.bind, Option.bind, Word.add_exact _ _ ha, Word.sub_exact _ _ hb,
    Word.ofNat_value hw]

theorem advanced_state {w : ℕ} {a v : LoopState w} (hr : 0 < a.remaining.value)
    (h : a.next.value+a.remaining.value < 2^w) (he : advance a = some v) :
    v.next.value = a.next.value+1 ∧ v.remaining.value = a.remaining.value-1 := by
  have H := Option.some.inj (he.symm.trans (advance_correct a hr h))
  rw [H]
  exact ⟨Word.ofNat_value (by omega), Word.ofNat_value ((Nat.sub_le ..).trans_lt a.remaining.fits)⟩

def runLoop {σ : Type} {m w : ℕ} (f : σ → Fin m → Option σ) (hm : m < 2^w) :
    (count : ℕ) → (u : LoopState w) → count = u.remaining.value →
      u.next.value + count ≤ m → σ → Option σ
  | 0, _, _, _, out => some out
  | j+1, u, hu, h, out =>
    match f out ⟨u.next.value,by omega⟩ with
    | none => none
    | some out =>
      match he : advance u with
      | none => none
      | some v =>
        have hv := advanced_state (by omega) (by omega : u.next.value+u.remaining.value < 2^w) he
        runLoop f hm j v (by omega) (by omega) out

theorem runLoop_spec {σ : Type} {m w : ℕ} (f : σ → Fin m → Option σ) (g : σ → Fin m → σ)
    (hm : m < 2^w) (count : ℕ) (u : LoopState w) (hu : count = u.remaining.value)
    (h : u.next.value+count ≤ m) (out : σ) (hg : ∀ s i, f s i = some (g s i)) :
    runLoop f hm count u hu h out = some (forFrom g count u.next.value h out) := by
  induction count generalizing u out with
  | zero => rfl
  | succ j ih =>
    rw [runLoop, forFrom, hg]
    have hr : 0 < u.remaining.value := by omega
    have H := advance_correct u hr (by omega : u.next.value+u.remaining.value < 2^w)
    dsimp only
    split
    · rename_i he
      simp [H] at he
    · rename_i v he
      have hv := advanced_state hr (by omega : u.next.value+u.remaining.value < 2^w) he
      rw [ih]
      apply congrArg some
      congr 1
      exact hv.1

def wholeLoop {σ : Type} {m w : ℕ} (f : σ → Fin m → Option σ) (h : m < 2^w) (s : σ) :
    Option σ :=
  runLoop f h m ⟨Word.ofNat w 0, Word.ofNat w m⟩ (Word.ofNat_value h).symm
    (by simp [Word.ofNat_value (show 0 < 2^w by positivity)]) s

theorem wholeLoop_spec {σ : Type} {m w : ℕ} (f : σ → Fin m → Option σ) (g : σ → Fin m → σ)
    (h : m < 2^w) (s : σ) (hg : ∀ s i, f s i = some (g s i)) :
    wholeLoop f h s = some ((List.finRange m).foldl g s) := by
  rw [wholeLoop, runLoop_spec f g _ _ _ _ _ _ hg]
  simp only [Word.ofNat_value (show 0 < 2^w by positivity)]
  exact congrArg some (forGates_spec g s)

end Grid.CircuitRun
