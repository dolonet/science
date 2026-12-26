import Grid.RectReaderPort
import Grid.DirectTargets

/-! Compose the recognizer with the exact framing and shape guard.
The width policy applies to the occurrences in the input record. -/
namespace Grid.RectReader
open ScanDigits Scan BookTape Physical SuccinctCost

def checkRecognition (allow : ℕ → ℕ → Bool) (bits : List Bool)
    (b : Engine) (p : Program) (witness : List Bool) : Option Bool :=
  if valid allow bits then Direct.checkBits bits b p witness else none

theorem checkRecognition_reject (allow : ℕ → ℕ → Bool) (bits : List Bool)
    (b : Engine) (p : Program) (witness : List Bool) (h : ¬ Formed allow bits) :
    checkRecognition allow bits b p witness = none := by
  have hw : ¬valid allow bits = true := fun hv => h ((exact_port allow bits).mp hv)
  simp only [checkRecognition,if_neg hw]

variable {d B : ℕ} {n : Point d} {l : List (Raw (Fin d) B)}
variable {D : Tape (screen n) l} {F : Book D}

theorem checkRecognition_eq (allow : ℕ → ℕ → Bool) (P : Wire.Port F)
    (hd : 0 < d) (hn : ∀ i, 1 ≤ n i) (ha : ∀ t ∈ l, allow t.pos.length t.neg.length = true)
    (b : Engine) (p : Program) (witness : List Bool) :
    checkRecognition allow P.bits b p witness = some (Fetch.runTape P b p witness) := by
  have hp := (exact_port allow P.bits).mpr ⟨d,B,n,l,D,F,hd,hn,P.valid,ha⟩
  rw [checkRecognition,if_pos hp,Direct.checkBits_eq]

end Grid.RectReader
