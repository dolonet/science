import Grid.RecognizeBits

/-! No reliance on uniqueness of the proof of well-formedness.
For each valid interpretation the same bit run decides its answer. -/
namespace Grid.Recognize
open Scan Physical Succinct SuccinctCost RectReader
variable {d B : ℕ} {n : Fin d → ℤ} {l : List (Raw (Fin d) B)}
variable {D : Tape (screen n) l} {F : Book D}
variable {r : Policy} {y : Goal} {b : Engine} {p : Program} {x : List Bool}

def Decision (r : Policy) (b : Engine) (p : Program) (y : Goal) :=
  ∀ x, (Proofs r b p x ↔ sense b (Yes r y x)) ∧
    ((b = .plain ∨ ∃ k, b = .horn k) → (test r b p x [] = true ↔ Yes r y x))

theorem reject (h : ¬Formed r x) :
    ¬Yes r y x ∧ (∀ b p w, test r b p x w = b.reverse) := by
  constructor
  · rintro ⟨d,B,n,l,D,F,hd,hn,hx,hr,_⟩
    exact h ⟨d,B,n,l,D,F,hd,hn,hx,hr⟩
  · intro b p w
    rw [test,checkRecognition_reject r x b p w h]
    rfl

theorem decide_all (h : Agrees r b p y) : Decision r b p y := by
  intro x
  by_cases hv : Formed r x
  · have hh := on_form h hv
    constructor
    · rw [hh]
      cases b <;> simp [sense,Engine.reverse]
    · have he := test_valid r b p hv []
      obtain ⟨d,B,n,l,D,F,hd,hn,hx,hr⟩ := hv
      have hh' : Direct.Verdict x b p (y n l) := h (F:=F) ⟨x,hx⟩ hd hn hr
      have hg := as_bits (r:=r) ⟨d,B,n,l,D,F,hd,hn,hx,hr⟩ hh'
      intro hb
      rw [he,hh'.2 hb,hh,hg]
      cases b <;> simp [sense,Engine.reverse]
  · obtain ⟨hn,ht⟩ := reject (y:=y) hv
    constructor
    · have he : Proofs r b p x ↔ b.reverse = true :=
        ⟨fun ⟨w,_,hw⟩ => (ht _ _ w).symm.trans hw,
          fun hw => ⟨[],Nat.zero_le _,(ht _ _ []).trans hw⟩⟩
      rw [he]
      cases b <;> simp [sense,Engine.reverse,hn]
    · rintro (rfl|⟨k,rfl⟩) <;> rw [ht] <;> simp [Engine.reverse,hn]

theorem same_answer (h : Agrees r b p y) (hv : Formed r x) {Y : Prop}
    (hh : Direct.Verdict x b p Y) : Yes r y x ↔ Y :=
  sense_inj b (((decide_all h x).1).symm.trans (as_bits hv hh))

end Grid.Recognize
