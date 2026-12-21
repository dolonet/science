import AllValues
import BuildField
import ModulusTime

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {E : I → Type} [∀ i, Field (E i)] {l : ∀ i, Numbering (E i)}

/-- Cast a unary natural number into the field by summing one for each mark. -/
theorem FieldTime.natCast (h : FieldTime x l) {n : I → ℕ}
    (hn : WordTime x (fun i => marks (n i))) :
    ValueTime x l (fun i => (n i : E i)) := by
  refine (h.sumFin hn (fun i _ => (1 : E i)) ?_).congr (fun _ => rfl) ?_
  · intro J B _ y s j env _idx
    exact (h.pull s env).one
  · intro i
    change marks ((l i).rank (∑ _ : Fin (n i), (1 : E i))).val =
      marks ((l i).rank (n i : E i)).val
    simp

variable {p : I → ℕ} [∀ i, Fact (p i).Prime]

/-- Tabulate a prime-field homomorphism by casting the natural residue representatives. -/
theorem FieldTime.primeMap (h : FieldTime x l)
    (base : WordTime x (fun i => marks (p i))) (φ : ∀ i, ZMod (p i) →+* E i) :
    MapTime x (fun i => Numbering.ofEquiv (primeIndex (p i))) l (fun i a => φ i a) := by
  refine MapTime.build _ (show SizeTime x (fun i => Numbering.ofEquiv (primeIndex (p i)))
    from base) h.size ?_
  intro J B _ y s a env ha
  have reps : WordTime y (fun j => marks (a j).val) := ha
  refine ((h.pull s env).natCast reps).congr (fun _ => rfl) ?_
  intro j
  change marks ((l (s j)).rank ((a j).val : E (s j))).val =
    marks ((l (s j)).rank (φ (s j) (a j))).val
  apply congrArg (fun z => marks ((l (s j)).rank z).val)
  rw [← map_natCast (φ (s j)), ZMod.natCast_zmod_val]

#print axioms FieldTime.natCast
#print axioms FieldTime.primeMap

end Andreev.Bit
