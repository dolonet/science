import Grid.WireControl

/-! Framed inputs and finite binary transcripts for all six classes.
A deterministic check uses no choices. A negative check is always
interpreted in the engine's sense. -/
namespace Grid.Physical.Wire
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}

variable {G : Book E}

def certificateLimit (M g : ℕ) := ((2*M+4)*(4*M+3))*(M+4)^g

def Recognizes (P : Port F) (b : Engine) (p : Program) (Y : Prop) :=
  ((∃ s, (decideBits P b p s).1 = true) ↔ sense b Y) ∧
  (sense b Y → ∃ t : List Bool, t.length ≤ certificateLimit P.bits.length (rank p) ∧
    ∀ s, decideBits P b p (t++s) = (true,s)) ∧
  ((b = .plain ∨ ∃ a, b = .horn a) → ((decideBits P b p []).1 = true ↔ Y))

theorem bitCount_bound (P : Port F) (b : Engine) :
    bitCount X b ≤ (2*P.bits.length+4)*(4*P.bits.length+3) := by
  have hh : B ≤ P.bits.length := P.valid.symm ▸ BookTape.bookTape_bound F
  have hc := D.listing.cells.trans hh
  cases b with
  | plain | horn _ => exact Nat.zero_le _
  | path =>
    apply Nat.mul_le_mul _ (by omega)
    have := BookTape.size_le_nat (2*X.card+2)
    unfold span digits
    omega
  | counterexample =>
    have h := Nat.mul_le_mul_right (4*P.bits.length+3)
      (show 1 ≤ 2*P.bits.length+4 by omega)
    rw [one_mul] at h
    exact hc.trans (le_trans (by omega) h)

theorem recognizes (hn : ∀ i, 1 ≤ n i) (P : Port G)
    {p : Program} {Y : Prop} (h : Checks G b p Y) : Recognizes P b p Y := by
  have he := (program_spec hn G p b).symm.trans h.1
  obtain ⟨hs,hc⟩ := input_spec hn P b p
  refine ⟨hs.trans he,?_,?_⟩
  · intro hy
    obtain ⟨t,ht,hr⟩ := hc (he.mpr hy)
    exact ⟨t,ht.trans (Nat.mul_le_mul_right _ (bitCount_bound P b)),hr⟩
  · intro hb
    rw [decideBits_eq,deterministic_binary hn G p hb,he]
    rcases hb with rfl|⟨_,rfl⟩ <;> rfl

def Five (P : Port G) (m : Method) :=
  let X := screen n
  let Y := models X (input l)
  (∀ a, Recognizes P (mode m) (searchAt m a) (Y ∈ Recognition.family n a)) ∧
    Recognizes P (mode m) (invAt m) (White.Closed X Y) ∧
    Recognizes P (mode m) (dictAt m) (Grid.Dictionary X Y)

theorem five (hn : ∀ i, 1 ≤ n i) (P : Port G) {m : Method} (h : AllFive G m) : Five P m :=
  ⟨fun a => recognizes hn P (h.1 a),recognizes hn P h.2.1,recognizes hn P h.2.2⟩

theorem targets (hn : ∀ i, 1 ≤ n i) (P : Port G) :
    (∀ p q, (∀ t ∈ l, t.pos.length ≤ p ∧ t.neg.length ≤ q) →
        Five P (signedMethod p q)) ∧
    ((∀ t ∈ l, t.pos.length + t.neg.length ≤ 2) → Five P (.inr .two)) ∧
    Five P (.inr .general) ∧
    Recognizes P .plain figureProgram (IsFigure (screen n) (models (screen n) (input l))) := by
  obtain ⟨hs,hw,hg,hf⟩ := listed_upper hn G
  exact ⟨fun p q h => five hn P (hs p q h),fun h => five hn P (hw h),
    five hn P hg,recognizes hn P hf⟩

end Grid.Physical.Wire
