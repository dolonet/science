import Grid.LiveTime

/-! Recognition through the controller with physical witness moves
and the additional live counters. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

def Decision (P : Port F) (b : Engine) (p : Program) (Y : Prop) : Prop :=
  let M := P.bits.length
  ((∃ s : List Bool, s.length ≤ certificateLimit M (rank p) ∧ run P b p s = true) ↔
    sense b Y) ∧
  ((b = .plain ∨ ∃ k, b = .horn k) → (run P b p [] = true ↔ Y)) ∧
  (∀ s, charge P b p s ≤ work M (rank p))

theorem decision (P : Port F) {b : Engine} {p : Program} {Y : Prop}
    (h : Fetch.Decision P b p Y) : Decision P b p Y := by
  refine ⟨?_,?_,charge_le P b p⟩
  · simpa only [run_eq] using h.1
  · intro hb
    simpa only [run_eq] using h.2.1 hb

/-- The extra word block is reserved even when there are no cells.
When there is an indexed vector request, `localPayload_layout` gives
its executable encoding in this block. -/
theorem scalar_reservation (P : Port F) (b : Engine) (p : Program) (s : List Bool)
    (t : ℕ) (r : State X l) (f : Family) (a : Job X) (u : ℕ) (v : WalkRegisters X)
    (ht : t ≤ steps P.bits.length (rank p)) (hu : u ≤ steps P.bits.length 38) :
    let M := P.bits.length
    occupation P b p s t r f a u v + (tracePayload M (rank p) (traceAt P b p s t)).length +
      (Grid.ScanDigits.encode (meterWidth M 38) (innerReads P r f a u)).length +
      9*localWidth M ≤ scalarCapacity M (rank p) := by
  dsimp only
  rw [tracePayload_length,Grid.ScanDigits.encode_length]
  have H := allocation P b p s t r f a u v ht hu
  unfold scalarCapacity
  omega

theorem cost_uniform (p : Program) :
    ∃ C e L : ℕ, ∀ {d B : ℕ} {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
      {D : Tape X l} {F : Book D} (P : Port F) (b : Engine) (s : List Bool),
    let M := P.bits.length
    charge P b p s + certificateLimit M (rank p) ≤ C*(M+1)^e ∧
    (scalarCapacity M (rank p) ≤ L*(M+2).size) ∧
    (totalCapacity M (rank p) .plain ≤ L*(M+2).size) ∧
    (totalCapacity M (rank p) .path ≤ L*(M+2).size) := by
  obtain ⟨C,e,ht⟩ := Live.polynomial (rank p)
  obtain ⟨L,hl⟩ := scalar_logarithmic (rank p)
  exact ⟨C,e,L,fun P b s => ⟨(Nat.add_le_add_right (charge_le P b p s) _).trans (ht _),
    hl _,by simpa only [totalCapacity,auxiliary,Nat.add_zero] using hl _,
    by simpa only [totalCapacity,auxiliary,Nat.add_zero] using hl _⟩⟩

variable {E : Tape (screen n) l} {G : Book E}

def AllTargets (P : Port G) (m : Method) :=
  let X := screen n
  let Y := models X (input l)
  (∀ a, Decision P (mode m) (searchAt m a) (Y ∈ Recognition.family n a)) ∧
    Decision P (mode m) (invAt m) (White.Closed X Y) ∧
    Decision P (mode m) (dictAt m) (Grid.Dictionary X Y)

theorem all_targets (P : Port G) {m : Method} (h : Fetch.AllTargets P m) : AllTargets P m :=
  ⟨fun a => decision _ (h.1 a),decision _ h.2.1,decision _ h.2.2⟩

theorem recognition (hn : ∀ i, 1 ≤ n i) (P : Port G) :
    (∀ p q, (∀ t ∈ l, t.pos.length ≤ p ∧ t.neg.length ≤ q) →
        AllTargets P (signedMethod p q)) ∧
    ((∀ t ∈ l, t.pos.length + t.neg.length ≤ 2) → AllTargets P (.inr .two)) ∧
    AllTargets P (.inr .general) ∧
    Decision P .plain figureProgram (IsFigure (screen n) (models (screen n) (input l))) := by
  obtain ⟨hs,hw,hg,hf⟩ := Fetch.recognition hn P
  exact ⟨fun p q h => all_targets P (hs p q h),fun h => all_targets P (hw h),
    all_targets P hg,decision P hf⟩

end Grid.Physical.Live
