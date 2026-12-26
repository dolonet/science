import Grid.RectReaderDecision
import Grid.DirectRow

/-! A language on all bit strings. In counterexample mode malformed
strings have an empty failure certificate. In the other modes they
have no accepting computation. -/
namespace Grid.Recognize
open Scan Physical Succinct SuccinctCost RectReader
variable {d B : ℕ} {n : Fin d → ℤ} {l : List (Raw (Fin d) B)}
variable {D : Tape (screen n) l} {F : Book D}

abbrev Policy := ℕ → ℕ → Bool
abbrev Goal := {d B : ℕ} → (Fin d → ℤ) → List (Raw (Fin d) B) → Prop

def Yes (r : Policy) (y : Goal) (x : List Bool) :=
  ∃ (d B : ℕ) (n : Fin d → ℤ) (l : List (Raw (Fin d) B))
    (D : Tape (screen n) l) (F : Book D),
    0 < d ∧ (∀ i, 1 ≤ n i) ∧ x = BookTape.bookTape F ∧
      (∀ t ∈ l, r t.pos.length t.neg.length = true) ∧ y n l

def test (r : Policy) (b : Engine) (p : Program) (x w : List Bool) : Bool :=
  (checkRecognition r x b p w).getD b.reverse

def Proofs (r : Policy) (b : Engine) (p : Program) (x : List Bool) :=
  ∃ w : List Bool, w.length ≤ Wire.certificateLimit x.length (rank p) ∧ test r b p x w = true

theorem test_valid (r : Policy) (b : Engine) (p : Program) {x : List Bool}
    (h : Formed r x) (w : List Bool) : test r b p x w = true ↔ Direct.checkBits x b p w = some true := by
  obtain ⟨d,B,n,l,D,F,hd,hn,hv,hr⟩ := h
  let P : Wire.Port F := ⟨x,hv⟩
  change (checkRecognition r P.bits b p w).getD b.reverse = true ↔
    Direct.checkBits P.bits b p w = some true
  rw [checkRecognition_eq r P hd hn hr,Direct.checkBits_eq]
  simp

def Agrees (r : Policy) (b : Engine) (p : Program) (y : Goal) :=
  ∀ {d B : ℕ} {n : Fin d → ℤ} {l : List (Raw (Fin d) B)}
    {D : Tape (screen n) l} {F : Book D} (P : Wire.Port F),
    0 < d → (∀ i, 1 ≤ n i) → (∀ t ∈ l, r t.pos.length t.neg.length = true) →
      Direct.Verdict P.bits b p (y n l)

theorem sense_inj (b : Engine) {Y Z : Prop} (h : sense b Y ↔ sense b Z) : Y ↔ Z := by
  cases b <;> simp [sense,Engine.reverse] at h <;> try exact h
  simpa only [not_not] using not_congr h

theorem as_bits {r : Policy} {b : Engine} {p : Program} {Y : Prop} {x : List Bool}
    (hv : Formed r x) (h : Direct.Verdict x b p Y) :
    Proofs r b p x ↔ sense b Y := by
  simpa only [Proofs,test_valid r b p hv] using h.1

theorem on_form {r : Policy} {y : Goal} {b : Engine} {p : Program}
    (h : Agrees r b p y) {x : List Bool} (hv : Formed r x) :
    Yes r y x ↔ sense b (Proofs r b p x) := by
  have he {d B : ℕ} (n : Fin d → ℤ) (l : List (Raw (Fin d) B))
      (D : Tape (screen n) l) (F : Book D)
      (hd : 0 < d) (hn : ∀ i, 1 ≤ n i) (hx : x = BookTape.bookTape F)
      (hr : ∀ t ∈ l, r t.pos.length t.neg.length = true) :
      y n l ↔ sense b (Proofs r b p x) := by
    have H := as_bits hv (h (F:=F) ⟨x,hx⟩ hd hn hr)
    rw [H]
    cases b <;> simp [sense,Engine.reverse]
  constructor
  · rintro ⟨d,B,n,l,D,F,hd,hn,hx,hr,hy⟩
    exact (he n l D F hd hn hx hr).mp hy
  · obtain ⟨d,B,n,l,D,F,hd,hn,hx,hr⟩ := hv
    exact fun H => ⟨d,B,n,l,D,F,hd,hn,hx,hr,(he n l D F hd hn hx hr).mpr H⟩

end Grid.Recognize
