import TableCompleteness

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A]
  {x : I → List A} {b s : I → ℕ}

/-- Concatenate the two ordered lists of bits. -/
theorem WordTime.finAppend (u : ∀ i, Fin (b i) → Bool) (v : ∀ i, Fin (s i) → Bool)
    (hu : WordTime x (fun i => List.ofFn (u i)))
    (hv : WordTime x (fun i => List.ofFn (v i))) :
    WordTime x (fun i => List.ofFn (Fin.append (u i) (v i))) := by
  refine (hu.append hv).congr (fun _ => rfl) ?_
  intro i
  exact (List.ofFn_fin_append (u i) (v i)).symm

/-- Drop the first block, using its unary length. -/
theorem WordTime.finSuffix (z : ∀ i, Fin (b i + s i) → Bool)
    (hz : WordTime x (fun i => List.ofFn (z i)))
    (hb : WordTime x (fun i => marks (b i)))
    (hs : WordTime x (fun i => marks (s i))) :
    WordTime x (fun i => List.ofFn (fun j : Fin (s i) => z i (Fin.natAdd (b i) j))) := by
  clear hs
  refine (hz.drop hb).congr (fun _ => rfl) ?_
  intro i
  rw [List.ofFn_add]
  simpa only [List.length_ofFn] using
    (List.drop_left (List.ofFn (fun j : Fin (b i) => z i (Fin.castAdd (s i) j)))
      (List.ofFn (fun j : Fin (s i) => z i (Fin.natAdd (b i) j))))

/-- Keep the first block, using its unary length. -/
theorem WordTime.finPrefix (z : ∀ i, Fin (b i + s i) → Bool)
    (hz : WordTime x (fun i => List.ofFn (z i)))
    (hb : WordTime x (fun i => marks (b i))) :
    WordTime x (fun i => List.ofFn (fun j : Fin (b i) => z i (Fin.castAdd (s i) j))) := by
  refine (hz.take hb).congr (fun _ => rfl) ?_
  intro i
  rw [List.ofFn_add]
  simpa only [List.length_ofFn] using
    (List.take_left (List.ofFn (fun j : Fin (b i) => z i (Fin.castAdd (s i) j)))
      (List.ofFn (fun j : Fin (s i) => z i (Fin.natAdd (b i) j))))

#print axioms WordTime.finAppend
#print axioms WordTime.finSuffix
#print axioms WordTime.finPrefix

end Andreev.Bit
