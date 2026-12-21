import DirectOrder

namespace Andreev.Bit

open DG29.TraceControls Andreev.Network Andreev.Unroll

private theorem cast_front {n m g : ℕ} (C : RawCircuit n g) (h : m = n) :
    ∃ C' : RawCircuit m g, circuitWord C' = circuitWord C ∧
      ∀ x : Fin n → Bool, C'.accepted (x ∘ Fin.cast h) = C.accepted x := by
  subst m
  exact ⟨C, rfl, fun _ => rfl⟩

/-- An empty program prefix preserves both the circuit word and acceptance. -/
theorem zero_front {n g : ℕ} (C : RawCircuit n g) :
    ∃ C' : RawCircuit (0+n) g, circuitWord C' = circuitWord C ∧
      (fun (p : Fin 0 → Bit) (x : Fin n → Bool) => C'.accepted (Fin.append (readPins p) x)) =
        (fun _ x => C.accepted x) := by
  obtain ⟨C', word, accepts⟩ := cast_front C (Nat.zero_add n)
  refine ⟨C', word, ?_⟩
  funext p x
  rw [Fin.append_left_nil _ _ rfl, accepts]

/-- The numeric table of a program with no pins is the empty word. -/
theorem empty_program {I : Type*} {A : Type} [Fintype A] (x : I → List A) (num : Numbering Bit)
    (p : ∀ _ : I, Fin 0 → Bit) : MapTime x (fun _ => Numbering.fin 0) (fun _ => num) p := by
  simpa [MapTime, Numbering.fin, numericTable] using
    (WordTime.fixed x ([] : List Bool))

end Andreev.Bit

#print axioms Andreev.Bit.zero_front
#print axioms Andreev.Bit.empty_program
