import Grid.FixedMatchingCompact
import Grid.FixedBudgetExact

namespace Grid.FixedMatching
open MatchCost FiniteProgram FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]

variable {m k : ℕ}

def ids (cs : List RawClause) : List ℕ :=
  (compact (cs.bind fun c => [c.1.1,c.2.1.1,c.2.2.1])).1

theorem ids_code {f : α → List RawClause} (hf : Realized f) :
    Realized (fun x => ids (f x)) :=
  compact_code (hf.bind (snd.left.left.cons
    (snd.right.left.left.cons (snd.right.right.left.cons (const [])))))

def ports (cs : List RawClause) := (ids cs).length * (cs.length+1)

theorem ports_code {f : α → List RawClause} (hf : Realized f) :
    Bounded (fun x => ports (f x)) :=
  (Bounded.len (ids_code hf)).mul ((Bounded.len hf).add (Bounded.const 1))

-- These elementary erasure identities parallel the bit-stream calculation.
private theorem numericOccurrences (cs : List RawClause) :
    (occurrences (inputFormula cs)).map Fin.val = cs.bind (fun c => [c.1.1,c.2.1.1,c.2.2.1]) := by
  rw [occurrences,List.bind_map]
  conv_rhs => rw [← List.finRange_map_get cs,List.map_bind]
  apply congrArg ((List.finRange cs.length).bind)
  funext j
  simp only [Function.comp_def,List.map_cons,List.map_nil,inputFormula]

private theorem insertFinValues (x : Fin m) (xs : List (Fin m)) :
    (List.orderedInsert (· ≤ ·) x xs).map Fin.val =
      List.orderedInsert (· ≤ ·) x.val (xs.map Fin.val) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x ≤ y
    · have hp : x.val ≤ y.val := h
      simp [List.orderedInsert,h,hp]
    · have hp : ¬x.val ≤ y.val := h
      simp [List.orderedInsert,h,hp,ih]

private theorem compactFinValues (xs : List (Fin m)) :
    (compact xs).1.map Fin.val = (compact (xs.map Fin.val)).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hm : x.val ∈ (compact (List.map Fin.val xs)).1 ↔ x ∈ (compact xs).1 := by
      rw [← ih,List.mem_map]
      exact ⟨fun ⟨z,hz,hz'⟩ => Fin.ext hz' ▸ hz,fun h => ⟨x,h,rfl⟩⟩
    simp only [compact,List.map_cons]
    by_cases h : x ∈ (compact xs).1
    · simp [h,hm,ih]
    · simp [h,hm,ih,insertFinValues]

theorem ids_eq (cs : List RawClause) :
    ids cs = (compact (occurrences (inputFormula cs))).1.map Fin.val := by
  rw [compactFinValues,numericOccurrences]; rfl

theorem ports_eq (cs : List RawClause) : ports cs = ThreeMatching.portCount (inputFormula cs) := by
  rw [ports,ids_eq,List.length_map,compact_occurrences,Finset.length_sort]; rfl

end Grid.FixedMatching
