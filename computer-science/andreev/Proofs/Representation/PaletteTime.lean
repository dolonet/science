import LinearReadout

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)}

private def paletteCoords (K : Type) [Field K] (a : ZMod 3) : K × K :=
  (if a = 1 then 1 else 0, if a = 2 then 1 else 0)

private theorem paletteCoords_injective (K : Type) [Field K] :
    Function.Injective (paletteCoords K) := by
  have distinguish : ∀ a b : ZMod 3, (a = 1 ↔ b = 1) → (a = 2 ↔ b = 2) → a = b := by
    decide
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply distinguish
  · by_cases ha : a = 1 <;> by_cases hb : b = 1 <;>
      simp [paletteCoords, ha, hb] at h₁ ⊢
  · by_cases ha : a = 2 <;> by_cases hb : b = 2 <;>
      simp [paletteCoords, ha, hb] at h₂ ⊢

/-- Encode three colors by the zero vector and the two coordinate vectors. -/
theorem FieldTime.palette (h : FieldTime x f) :
    ∃ enc : ∀ i, ZMod 3 ↪ (Fin 2 → F i),
      MapTime x (fun _ => colorNum) (fun i => (f i).two) (fun i a => enc i a) := by
  let enc (i : I) : ZMod 3 ↪ (Fin 2 → F i) :=
    ⟨fun a => orderedPair (F i) (paletteCoords (F i) a),
      (orderedPair (F i)).injective.comp (paletteCoords_injective (F i))⟩
  have colors : SizeTime x (fun _ => colorNum) := WordTime.fixed x (marks 3)
  refine ⟨enc, MapTime.build _ colors h.size.two ?_⟩
  intro J B _ y s a env ha
  have field := h.pull s env
  have one : ValueTime y (fun _ => colorNum) (fun _ => (1 : ZMod 3)) := WordTime.fixed y _
  have two : ValueTime y (fun _ => colorNum) (fun _ => (2 : ZMod 3)) := WordTime.fixed y _
  apply ValueTime.two field.size
  · simpa [enc, paletteCoords, orderedPair] using
      (ValueTime.iteProp (ha.eq one) field.one field.zero)
  · simpa [enc, paletteCoords, orderedPair] using
      (ValueTime.iteProp (ha.eq two) field.one field.zero)

/-- The zero vector has a polynomial-time index. -/
theorem FieldTime.zeroTwo (h : FieldTime x f) :
    ValueTime x (fun i => (f i).two) (fun i => (0 : Fin 2 → F i)) :=
  ValueTime.two h.size h.zero h.zero

/-- Compute vector subtraction coordinatewise. -/
theorem ValueTime.subTwo (h : FieldTime x f) {a b : ∀ i, Fin 2 → F i}
    (ha : ValueTime x (fun i => (f i).two) a) (hb : ValueTime x (fun i => (f i).two) b) :
    ValueTime x (fun i => (f i).two) (fun i => a i - b i) := by
  have zero : ValueTime x (fun _ => Numbering.fin 2) (fun _ => 0) := WordTime.fixed x _
  have one : ValueTime x (fun _ => Numbering.fin 2) (fun _ => 1) := WordTime.fixed x _
  exact ValueTime.two h.size
    (h.sub (ha.atTwo h.size zero) (hb.atTwo h.size zero))
    (h.sub (ha.atTwo h.size one) (hb.atTwo h.size one))

/-- Compute vector negation by subtracting from zero. -/
theorem ValueTime.negTwo (h : FieldTime x f) {a : ∀ i, Fin 2 → F i}
    (ha : ValueTime x (fun i => (f i).two) a) :
    ValueTime x (fun i => (f i).two) (fun i => -a i) := by
  simpa only [zero_sub] using ValueTime.subTwo h h.zeroTwo ha

#print axioms FieldTime.palette
#print axioms FieldTime.zeroTwo
#print axioms ValueTime.subTwo
#print axioms ValueTime.negTwo

end Andreev.Bit
