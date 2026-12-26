import Grid.RSpaceWord
import Grid.RegLocalSeek

/-! Read-only input services. A seek charges its actual forward and
return distances, and the length scan increments one binary counter
for each cell visited. The suffix is the external head's view. -/
namespace Grid.Register.RSpace
open CircuitRun

def seekWord {w : ℕ} (a : Word w) (s : Bits) : Work (Word w) :=
  ⟨asWord w ((RegLocal.readRestored a s).getD false),3*min a.value s.length+2⟩

theorem seekWord_value {w : ℕ} (a : Word w) (s : Bits) (h : 1 < 2^w) :
    (seekWord a s).result.value = (bit s a.value).toNat := by
  simp only [seekWord,asWord,RegLocal.readRestored_exact,bit]
  exact Word.ofNat_value ((Bool.toNat_le _).trans_lt h)

def lengthPass {w : ℕ} : Bits → Word w → ℕ → Work (Option (Word w))
  | [],a,c => ⟨some a,c+1⟩
  | _::s,a,c =>
    match a.add (Word.ofNat w 1) with
    | none => ⟨none,c+2⟩
    | some b => lengthPass s b (c+2)

theorem lengthPass_exact {w : ℕ} (s : Bits) (a : Word w) (c : ℕ)
    (hw : 1 < 2^w) (h : a.value+s.length < 2^w) :
    lengthPass s a c = ⟨some (Word.ofNat w (a.value+s.length)),c+2*s.length+1⟩ := by
  induction s generalizing a c with
  | nil => simp [lengthPass,Word.ofNat_back]
  | cons b s ih =>
    have ha : a.value+1 < 2^w := by simp only [List.length_cons] at h; omega
    have he := Word.add_exact a (Word.ofNat w 1) (by rwa [Word.ofNat_value hw])
    rw [Word.ofNat_value hw] at he
    rw [lengthPass,he]
    change lengthPass s (Word.ofNat w (a.value+1)) (c+2) = _
    rw [ih]
    · simp only [Word.ofNat_value ha,List.length_cons]
      rw [show a.value+1+s.length = a.value+(s.length+1) by omega]
      rw [show c+2+2*s.length+1 = c+2*(s.length+1)+1 by omega]
    · rw [Word.ofNat_value ha]
      simp only [List.length_cons] at h
      omega

def countBits (w : ℕ) (s : Bits) := lengthPass s (Word.ofNat w 0) 0

theorem countBits_exact (w : ℕ) (s : Bits) (hw : 1 < 2^w) (hs : s.length < 2^w) :
    countBits w s = ⟨some (Word.ofNat w s.length),2*s.length+1⟩ := by
  unfold countBits
  have hz : (Word.ofNat w 0).value = 0 := Word.ofNat_value (Nat.two_pow_pos w)
  rw [lengthPass_exact s _ _ hw (by simpa only [hz,zero_add] using hs),hz,zero_add,zero_add]

def digitWord {w : ℕ} (a : Word w) : Work (Word w) :=
  ⟨Word.ofNat w (binarySize a.value),2*binarySize a.value+1⟩

theorem digitWord_exact {w : ℕ} (a : Word w) : (digitWord a).result.value = binarySize a.value := by
  apply Word.ofNat_value
  rw [binarySize_spec]
  exact (Nat.size_le.mpr (Nat.lt_two_pow a.value)).trans_lt a.fits

theorem digit_state {w : ℕ} (a : Word w) (j : ℕ) (h : j ≤ binarySize a.value) :
    a.value / 2^j < 2^w ∧ j < 2^w := by
  refine ⟨(Nat.div_le_self ..).trans_lt a.fits,?_⟩
  rw [binarySize_spec] at h
  exact (h.trans (Nat.size_le.mpr (Nat.lt_two_pow a.value))).trans_lt a.fits

end Grid.Register.RSpace
