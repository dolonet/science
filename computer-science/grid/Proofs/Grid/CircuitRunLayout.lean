import Grid.CircuitRunSigned

/-! The clock and circuit layout are computed with checked binary
register operations. All layout words stay live while a gate is emitted. -/
namespace Grid.CircuitRun
open Grid.TimeCircuit Grid.Complexity.CookTableau

def capacity (S c d n : ℕ) :=
  (2*d+2) * binarySize (n+1) + binarySize (scaleConstant S c d) + 7

theorem capacity_fits (S c d n : ℕ) : controlBound S c d n < 2 ^ capacity S c d n := by
  have H : wordWidth S c d n ≤ capacity S c d n := by
    simpa only [capacity, binarySize_spec] using wordWidth_logarithmic S c d n
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_add_right _ 6).trans H))

structure Layout (w : ℕ) where
  inputLength : Word w
  symbols : Word w
  stride : Word w
  clock : Word w
  band : Word w
  sectionSize : Word w
  gates : Word w

def layout (w S c degree n : ℕ) : Option (Layout w) := do
  let one := Word.ofNat w 1
  let two := Word.ofNat w 2
  let n₀ := Word.ofNat w n
  let S₀ := Word.ofNat w S
  let slots₀ := Word.ofNat w (slots S)
  let c₀ := Word.ofNat w c
  let base ← n₀.add one
  let elapsed ← base.powLoop degree one
  let T ← c₀.mul elapsed
  let twice ← T.add T
  let band₁ ← n₀.add twice
  let B ← band₁.add one
  let T₁ ← T.add one
  let stride₁ ← S₀.mul slots₀
  let layer ← B.mul stride₁
  let body ← T₁.mul layer
  let final₁ ← B.mul S₀
  let final ← final₁.add one
  let together ← body.add final
  let m ← two.add together
  some ⟨n₀,S₀,slots₀,T,B,body,m⟩

def exactLayout (w S c degree n : ℕ) : Layout w :=
  let T := clock c degree n
  let B := band n T
  ⟨Word.ofNat w n,Word.ofNat w S,Word.ofNat w (slots S),Word.ofNat w T,
    Word.ofNat w B,Word.ofNat w (bodySize S B T),Word.ofNat w (gateCount S B T)⟩

theorem add_ofNat {w a b : ℕ} (h : a+b < 2^w) :
    (Word.ofNat w a).add (Word.ofNat w b) = some (Word.ofNat w (a+b)) := by
  have ha := (Nat.le_add_right a b).trans_lt h
  have hb := (Nat.le_add_left b a).trans_lt h
  simpa only [Word.ofNat_value ha, Word.ofNat_value hb] using Word.add_exact
    (Word.ofNat w a) (Word.ofNat w b) (by simpa only [Word.ofNat_value ha, Word.ofNat_value hb] using h)

theorem mul_ofNat {w a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) (h : a*b < 2^w) :
    (Word.ofNat w a).mul (Word.ofNat w b) = some (Word.ofNat w (a*b)) := by
  simpa only [Word.ofNat_value ha, Word.ofNat_value hb] using Word.mul_exact
    (Word.ofNat w a) (Word.ofNat w b) (by simpa only [Word.ofNat_value ha, Word.ofNat_value hb] using h)

theorem layout_correct (w S c degree n : ℕ) (hS : 0 < S)
    (hU : controlBound S c degree n < 2^w) :
    layout w S c degree n = some (exactLayout w S c degree n) := by
  let T := clock c degree n
  let B := band n T
  let U := controlBound S c degree n
  have hB : 0 < B := by simp only [B,band]; omega
  have H (a : ℕ) (he : a ≤ U) : a < 2^w := he.trans_lt hU
  have hc := clock_registers S c degree n hS degree le_rfl
  have h₀ : n+1 < 2^w := H _ (hc _ (by simp))
  have hone : 1 < 2^w := (Nat.le_add_left ..).trans_lt h₀
  have h₂ : (n+1)^degree < 2^w := H _ (hc _ (by simp))
  have h₃ : c < 2^w := H _ (hc _ (by simp))
  have h₄ : T < 2^w := H _ (hc _ (by simp [T]))
  have h₅ : B < 2^w := H _ (hc _ (by simp [B,T]))
  have h₆ : T+1 < 2^w := H _ (hc _ (by simp [T]))
  have h₇ : T+T < 2^w := (show T+T ≤ B by simp only [B,band]; omega).trans_lt h₅
  have h₈ : n+(T+T) < 2^w := (show n+(T+T) ≤ B by simp only [B,band]; omega).trans_lt h₅
  have h₉ : n+(T+T)+1 = B := by simp only [B,band]; omega
  have hcap := control_gate_bound S c degree n
  have hl (a : ℕ) (ha : a ∈ [S, B, T, T+1, B*S, B*S+1, slots S, S*slots S,
        B*(S*slots S), bodySize S B T, gateCount S B T, gateCount S B T+2,
        gateCount S B T+3, gateCount S B T+4]) : a < 2^w :=
    H _ ((layout_words hS hB a ha).trans hcap)
  have hpow : (Word.ofNat w (n+1)).powLoop degree (Word.ofNat w 1) =
      some (Word.ofNat w ((n+1)^degree)) := by
    have H₁ : 0 < (Word.ofNat w (n+1)).value := by rw [Word.ofNat_value h₀]; omega
    have H₂ : (Word.ofNat w 1).value * (Word.ofNat w (n+1)).value^degree < 2^w := by
      simpa only [Word.ofNat_value hone, Word.ofNat_value h₀, one_mul] using h₂
    simpa only [Word.ofNat_value hone, Word.ofNat_value h₀, one_mul] using
      Word.powLoop_exact (Word.ofNat w (n+1)) (Word.ofNat w 1) degree H₁ H₂
  have hpre : bodySize S B T+(B*S+1) < 2^w := by
    apply lt_of_le_of_lt (by unfold gateCount; omega) (hl (gateCount S B T) (by simp))
  have kind : 2 + (bodySize S B T + (B*S+1)) < 2^w := hl (gateCount S B T) (by simp)
  have he := hl (bodySize S B T) (by simp)
  have ha := hl S (by simp)
  have hs := hl (slots S) (by simp)
  have hx := hl (S*slots S) (by simp)
  have hy := hl (B*(S*slots S)) (by simp)
  have hf := hl (B*S) (by simp)
  have hz := hl (B*S+1) (by simp)
  dsimp only [T,B,clock,band,bodySize] at h₄ h₅ h₆ h₇ h₈ h₉ hpre kind he hy hf hz
  simp only [layout, Bind.bind, Option.bind, add_ofNat h₀, hpow,
    mul_ofNat h₃ h₂ h₄, add_ofNat h₇, add_ofNat h₈, add_ofNat (h₉.symm ▸ h₅),
    h₉, add_ofNat h₆, mul_ofNat ha hs hx, mul_ofNat h₅ hx hy, mul_ofNat h₆ hy he,
    mul_ofNat h₅ ha hf, add_ofNat hz, add_ofNat hpre, add_ofNat kind]
  rfl

end Grid.CircuitRun
