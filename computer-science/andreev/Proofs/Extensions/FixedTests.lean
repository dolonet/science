import VectorRows

namespace Andreev.Bit

variable {I : Type*} {A S : Type} [Fintype A] [Finite S] {x : I → List A}

/-- Quantify over a fixed finite alphabet, independently of the input length. -/
theorem WordTime.allFixed {p : I → S → Prop}
    (h : ∀ a, WordTime x (fun i => [truthBit (p i a)])) :
    WordTime x (fun i => [truthBit (∀ a, p i a)]) := by
  classical
  letI := Fintype.ofFinite S
  have v := WordTime.assemble (v := fun i a => truthBit (p i a)) h
  refine (v.trans (WordTime.symbol _ (fun g => [truthBit (∀ a, g a = true)]))).congr
    (fun _ => rfl) ?_
  intro i
  simp only [truthBit_iff]

theorem WordTime.anyFixed {p : I → S → Prop}
    (h : ∀ a, WordTime x (fun i => [truthBit (p i a)])) :
    WordTime x (fun i => [truthBit (∃ a, p i a)]) := by
  have all := WordTime.allFixed (p := fun i a => ¬p i a) (fun a => (h a).truthNot)
  simpa only [not_forall,not_not] using all.truthNot

#print axioms WordTime.allFixed
#print axioms WordTime.anyFixed

end Andreev.Bit
