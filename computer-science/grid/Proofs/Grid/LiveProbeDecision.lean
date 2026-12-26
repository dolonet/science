import Grid.LiveProbeSpace

/-! Recognition through the version that executes and bills each
indexed assignment query. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

def ProbeDecision (P : Port F) (b : Engine) (p : Program) (Y : Prop) : Prop :=
  ((∃ s : List Bool, s.length ≤ certificateLimit P.bits.length (rank p) ∧
      probeRecognize P b p s = true) ↔ sense b Y) ∧
  ((b = .plain ∨ ∃ k, b = .horn k) → (probeRecognize P b p [] = true ↔ Y))

theorem probe_decision (P : Port F) {b : Engine} {p : Program} {Y : Prop}
    (h : Fetch.Decision P b p Y) : ProbeDecision P b p Y := by
  obtain ⟨h₁,h₂,_⟩ := decision P h
  exact ⟨by simpa only [probeRecognize_exact] using h₁,
    by simpa only [probeRecognize_exact] using h₂⟩

variable {E : Tape (screen n) l} {G : Book E}

def ProbeTargets (P : Port G) (m : Method) :=
  let X := screen n
  let Y := models X (input l)
  (∀ a, ProbeDecision P (mode m) (searchAt m a) (Y ∈ Recognition.family n a)) ∧
    ProbeDecision P (mode m) (invAt m) (White.Closed X Y) ∧
    ProbeDecision P (mode m) (dictAt m) (Grid.Dictionary X Y)

theorem probe_targets (P : Port G) {m : Method} (h : Fetch.AllTargets P m) : ProbeTargets P m :=
  ⟨fun a => probe_decision _ (h.1 a),probe_decision _ h.2.1,probe_decision _ h.2.2⟩

theorem probe_recognition (hn : ∀ i, 1 ≤ n i) (P : Port G) :
    (∀ p q, (∀ t ∈ l, t.pos.length ≤ p ∧ t.neg.length ≤ q) →
        ProbeTargets P (signedMethod p q)) ∧
    ((∀ t ∈ l, t.pos.length + t.neg.length ≤ 2) → ProbeTargets P (.inr .two)) ∧
    ProbeTargets P (.inr .general) ∧
    ProbeDecision P .plain figureProgram (IsFigure (screen n) (models (screen n) (input l))) := by
  obtain ⟨hs,hw,hg,hf⟩ := Fetch.recognition hn P
  exact ⟨fun p q h => probe_targets P (hs p q h),fun h => probe_targets P (hw h),
    probe_targets P hg,probe_decision P hf⟩

end Grid.Physical.Live
