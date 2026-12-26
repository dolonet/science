import Grid.DirectGuard
import Grid.DirectoryReduction

/-! Recognition on bit strings. In the two deterministic modes an
empty witness suffices. For either nondeterministic mode the bound
on the witness length is fixed before the directory is given. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

open Wire (certificateLimit Port)

def Verdict (bits : List Bool) (b : Engine) (p : Program) (Y : Prop) : Prop :=
  ((∃ s : List Bool, s.length ≤ certificateLimit bits.length (rank p) ∧
    checkBits bits b p s = some true) ↔ sense b Y) ∧
  ((b = .plain ∨ ∃ k, b = .horn k) → (checkBits bits b p [] = some true ↔ Y))

theorem verdict {P : Port F} {b : Engine} {p : Program} {Y : Prop}
    (h : Fetch.Decision P b p Y) : Verdict P.bits b p Y := by
  simp only [Verdict,checkBits_eq,Option.some.injEq]
  exact ⟨h.1,h.2.1⟩

def Five (bits : List Bool) (a : Method) (n : Fin d → ℤ) (Y : Finset (Finset (Point (Fin d)))) :=
  (∀ j, Verdict bits (mode a) (searchAt a j) (Y ∈ Recognition.family n j)) ∧
    Verdict bits (mode a) (invAt a) (White.Closed (screen n) Y) ∧
    Verdict bits (mode a) (dictAt a) (Grid.Dictionary (screen n) Y)

variable {G : Book E}

theorem five {P : Port G} {a : Method} (h : Fetch.AllTargets P a) :
    Five P.bits a n (models (screen n) (input l)) :=
  ⟨fun j => verdict (h.1 j),verdict h.2.1,verdict h.2.2⟩

theorem upper (hn : ∀ i, 1 ≤ n i) (P : Port G) :
    let Y := models (screen n) (input l)
    (∀ p q, (∀ t ∈ l, t.pos.length ≤ p ∧ t.neg.length ≤ q) →
        Five P.bits (signedMethod p q) n Y) ∧
    ((∀ t ∈ l, t.pos.length + t.neg.length ≤ 2) → Five P.bits (.inr .two) n Y) ∧
    Five P.bits (.inr .general) n Y ∧
    Verdict P.bits .plain figureProgram (IsFigure (screen n) Y) := by
  obtain ⟨hs,hw,hg,hf⟩ := Fetch.recognition hn P
  exact ⟨fun p q h => five (hs p q h),fun h => five (hw h),five hg,verdict hf⟩

end Grid.Physical.Direct
