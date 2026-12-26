import Grid.RowBridgeComplexity

/-! A physical input-head walk and return. The unread suffix is a
view of read-only input. The output contains only one bit and two
binary counters. A seek past the last input cell stops at the end. -/
namespace Grid.RegLocal
open Grid.CircuitRun

structure Observation (w : ℕ) where
  answer : Option Bool
  position : Word w

def seekFrom {w : ℕ} : ℕ → LoopState w → List Bool → Option (Observation w)
  | _, u, [] => some ⟨none,u.next⟩
  | 0, u, b::_ => some ⟨some b,u.next⟩
  | k+1, u, _::bs => (advance u).bind (fun v => seekFrom k v bs)

theorem seekFrom_exact {w : ℕ} (u : LoopState w) (bits : List Bool) (k : ℕ)
    (hk : k = u.remaining.value) (hu : u.next.value+k < 2^w) :
    seekFrom k u bits = some ⟨bits.get? k,Word.ofNat w (u.next.value+min k bits.length)⟩ := by
  induction k generalizing u bits with
  | zero =>
    cases bits <;> simp [seekFrom,Word.ofNat_back]
  | succ k ih =>
    cases bits with
    | nil => simp [seekFrom,Word.ofNat_back]
    | cons b bits =>
      have hr : 0 < u.remaining.value := by omega
      have hh : u.next.value+u.remaining.value < 2^w := by omega
      have hn : u.next.value+1 < 2^w := by omega
      have hR : k < 2^w := by omega
      have he := advance_correct u hr hh
      rw [show u.remaining.value-1 = k by omega] at he
      rw [seekFrom,he,Option.some_bind]
      let v : LoopState w := ⟨Word.ofNat w (u.next.value+1),Word.ofNat w k⟩
      have hv : v.next.value = u.next.value+1 := Word.ofNat_value hn
      have hres := ih v bits (Word.ofNat_value hR).symm (by rw [hv]; omega)
      change seekFrom k v bits = _
      rw [hres,hv,List.length_cons,Nat.succ_min_succ]
      congr 2
      congr 1
      omega

/-- Returning to the start moves the external input head once per
decrement of the binary position. There is no stored traversed prefix. -/
def rewind {w : ℕ} : ℕ → Word w → Option (Word w)
  | 0, p => some p
  | j+1, p => (p.sub (Word.ofNat w 1)).bind (rewind j)

theorem rewind_exact {w : ℕ} (j : ℕ) (u : Word w) (h : j ≤ u.value) :
    rewind j u = some (Word.ofNat w (u.value-j)) := by
  induction j generalizing u with
  | zero => simp [rewind,Word.ofNat_back]
  | succ j ih =>
    have H : 1 < 2^w := (by omega : 1 ≤ u.value).trans_lt u.fits
    have H₁ : u.value-1 < 2^w := (Nat.sub_le ..).trans_lt u.fits
    have he := Word.sub_exact u (Word.ofNat w 1) (by rw [Word.ofNat_value H]; omega)
    rw [Word.ofNat_value H] at he
    rw [rewind,he,Option.some_bind,ih _ (by rw [Word.ofNat_value H₁]; omega),Word.ofNat_value H₁]
    congr 2
    omega

def readRestored {w : ℕ} (a : Word w) (bits : List Bool) : Option Bool := do
  let r ← seekFrom a.value ⟨Word.ofNat w 0,a⟩ bits
  let _ ← rewind r.position.value r.position
  r.answer

theorem readRestored_exact {w : ℕ} (a : Word w) (bits : List Bool) :
    readRestored a bits = bits.get? a.value := by
  have ha : (Word.ofNat w 0).value = 0 := Word.ofNat_value (Nat.two_pow_pos w)
  let u : LoopState w := ⟨Word.ofNat w 0,a⟩
  have hz : u.next.value = 0 := ha
  have hf : u.next.value+a.value < 2^w := by
    rw [hz,zero_add]
    exact a.fits
  have H := seekFrom_exact u bits a.value rfl hf
  rw [hz,zero_add] at H
  unfold readRestored
  change (seekFrom a.value u bits).bind _ = _
  rw [H,Option.some_bind]
  rw [rewind_exact _ _ le_rfl]
  rfl

theorem seek_moves {w : ℕ} (a : Word w) (bits : List Bool) :
    ∃ r : Observation w, seekFrom a.value ⟨Word.ofNat w 0,a⟩ bits = some r ∧
      r.position.value = min a.value bits.length ∧
      r.position.value ≤ bits.length ∧
      rewind r.position.value r.position = some (Word.ofNat w 0) := by
  have ha : (Word.ofNat w 0).value = 0 := Word.ofNat_value (Nat.two_pow_pos w)
  have he := seekFrom_exact ⟨Word.ofNat w 0,a⟩ bits a.value rfl (by
    dsimp only
    rw [ha]
    simpa using a.fits)
  have h : min a.value bits.length < 2^w := (min_le_left ..).trans_lt a.fits
  rw [ha,zero_add] at he
  refine ⟨_,he,Word.ofNat_value h,?_,?_⟩
  · rw [Word.ofNat_value h]
    exact min_le_right ..
  · rw [rewind_exact _ _ le_rfl,Nat.sub_self]

theorem seek_frame {w : ℕ} (u : LoopState w) {j : ℕ} (h : j = u.remaining.value) :
    (serializeWords u.words).length = 3*w ∧ j < 2^w := by
  refine ⟨?_,h ▸ u.remaining.fits⟩
  rw [serializeWords_length]
  rfl

end Grid.RegLocal
