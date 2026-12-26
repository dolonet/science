import Grid.FetchSpace

/-! Uniform bounds for the fixed programs of Theorem 16. The constants
are chosen before the input dimension, screen, term lists, order of
the directory, and contents of the read-only witness port. -/
namespace Grid.Physical.Fetch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire Dispatch

def runTape (P : Port F) (b : Engine) (p : Program) (s : List Bool) :=
  output (issue P (act P b) (root D b p) s (rank p)).value.1

theorem runTape_eq (P : Port F) (b : Engine) (p : Program) (s : List Bool) :
    runTape P b p s = (decideBits P b p s).1 := by
  rw [runTape,(outer_charge P b p s (act P b) (act_eq _ _)).1]
  rfl

theorem cost_uniform (p : Program) :
    ∃ C e L : ℕ, ∀ {d B : ℕ} {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
      {D : Tape X l} {F : Book D} (P : Port F) (b : Engine) (s : List Bool),
    let M := P.bits.length
    charge P b p s + certificateLimit M (rank p) ≤ C*(M+1)^e ∧
    ∀ (t : ℕ) (r : State X l) (f : Family) (a : Job X) (u : ℕ) (v : WalkRegisters X),
      t ≤ steps M (rank p) → u ≤ steps M 38 →
      occupation P b p s t r f a u v ≤ L*(M+2).size := by
  obtain ⟨C,e,ht⟩ := polynomial (rank p)
  obtain ⟨L,hl⟩ := logarithmic (rank p)
  refine ⟨C,e,L,?_⟩
  intro d B X l D F P b s
  exact ⟨(Nat.add_le_add_right (charge_le P b p s) _).trans (ht _),
    fun t r f a u v h₁ h₂ => (allocation P b p s t r f a u v h₁ h₂).trans (hl _)⟩

def Decision (P : Port F) (b : Engine) (p : Program) (Y : Prop) : Prop :=
  let M := P.bits.length
  ((∃ s : List Bool, s.length ≤ certificateLimit M (rank p) ∧ runTape P b p s = true) ↔
    sense b Y) ∧
  ((b = .plain ∨ ∃ k, b = .horn k) → (runTape P b p [] = true ↔ Y)) ∧
  (∀ s, charge P b p s ≤ work M (rank p)) ∧
  (∀ s t r f a u v, t ≤ steps M (rank p) → u ≤ steps M 38 →
    occupation P b p s t r f a u v ≤ capacity M (rank p))

theorem decision (P : Port F) {p : Program} {Y : Prop} (h : Recognizes P b p Y) :
    Decision P b p Y := by
  refine ⟨⟨?_,?_⟩,fun hb => by rw [runTape_eq]; exact h.2.2 hb,
    charge_le P b p,allocation P b p⟩
  · rintro ⟨s,_,hs⟩
    rw [runTape_eq] at hs
    exact h.1.mp ⟨s,hs⟩
  · intro hy
    obtain ⟨s,hs,hh⟩ := h.2.1 hy
    have he := hh []
    rw [List.append_nil] at he
    exact ⟨s,hs,by rw [runTape_eq,he]⟩

variable {G : Book E}

def AllTargets (P : Port G) (m : Method) :=
  let X := screen n
  let Y := models X (input l)
  (∀ a, Decision P (mode m) (searchAt m a) (Y ∈ Recognition.family n a)) ∧
    Decision P (mode m) (invAt m) (White.Closed X Y) ∧
    Decision P (mode m) (dictAt m) (Grid.Dictionary X Y)

theorem all_targets (P : Port G) {m : Method} (h : Five P m) :
    AllTargets P m :=
  ⟨fun a => decision _ (h.1 a),decision _ h.2.1,decision _ h.2.2⟩

theorem recognition (hn : ∀ i, 1 ≤ n i) (P : Port G) :
    (∀ p q, (∀ t ∈ l, t.pos.length ≤ p ∧ t.neg.length ≤ q) →
        AllTargets P (signedMethod p q)) ∧
    ((∀ t ∈ l, t.pos.length + t.neg.length ≤ 2) → AllTargets P (.inr .two)) ∧
    AllTargets P (.inr .general) ∧
    Decision P .plain figureProgram (IsFigure (screen n) (models (screen n) (input l))) := by
  obtain ⟨hs,hw,hg,hf⟩ := Wire.targets hn P
  exact ⟨fun p q h => all_targets P (hs p q h),fun h => all_targets P (hw h),
    all_targets P hg,decision P hf⟩

end Grid.Physical.Fetch
