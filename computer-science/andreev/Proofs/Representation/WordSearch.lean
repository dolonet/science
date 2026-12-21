import WordArrayBuild
import MembershipField

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A]
  {x : I → List A} {n : I → ℕ}

private theorem any_eq_not_isEmpty_bind {C : Type} (f : C → Bool) (l : List C) :
    l.any f = !(l.bind (fun j => if f j then [()] else [])).isEmpty := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    cases h : f j <;> simp [h, ih]

/-- Test whether a predicate holds at an index in a computed range. -/
theorem WordTime.anyFin (f : ∀ t, Fin (n t) → Bool)
    (count : WordTime x (fun t => marks (n t)))
    (elem : WordTime
      (fun k : (t : I) × Fin (n t) => wordPair (x k.1) (marks k.2.val))
      (fun k => [f k.1 k.2])) :
    WordTime x (fun t => [(List.finRange (n t)).any (f t)]) := by
  have hits := WordTime.rangeBind (fun t j => if f t j then [()] else []) count
    (elem.trans (WordTime.symbol _ (fun b => if b then [()] else [])))
  refine (hits.trans (WordTime.testEmpty _ (fun empty => [!empty]))).congr (fun _ => rfl) ?_
  intro t
  exact congrArg (fun b => [b]) (any_eq_not_isEmpty_bind (f t) _).symm

private theorem all_eq_not_any_not {C : Type} (f : C → Bool) (l : List C) :
    l.all f = !(l.any (fun j => !f j)) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    cases h : f j <;> simp [h, ih]

/-- Test whether a predicate holds at every index in a computed range. -/
theorem WordTime.allFin (f : ∀ t, Fin (n t) → Bool)
    (count : WordTime x (fun t => marks (n t)))
    (elem : WordTime
      (fun k : (t : I) × Fin (n t) => wordPair (x k.1) (marks k.2.val))
      (fun k => [f k.1 k.2])) :
    WordTime x (fun t => [(List.finRange (n t)).all (f t)]) := by
  have failure := WordTime.anyFin (fun t j => !f t j) count
    (elem.trans (WordTime.symbol _ (fun b => [!b])))
  refine (failure.trans (WordTime.symbol _ (fun b => [!b]))).congr (fun _ => rfl) ?_
  intro t
  exact congrArg (fun b => [b]) (all_eq_not_any_not (f t) _).symm

private theorem bind_unique {C B : Type} {a : C} {p : C → Bool}
    (value : C → List B) (ok : ∀ j, p j = true ↔ j = a)
    {l : List C} (nodup : l.Nodup) (mem : a ∈ l) :
    (l.bind (fun j => if p j then value j else [])) = value a := by
  induction l with
  | nil => simp at mem
  | cons j l ih =>
    obtain ⟨absent, tailNodup⟩ := List.nodup_cons.mp nodup
    by_cases h : j = a
    · subst j
      have tailEmpty : (l.bind (fun j => if p j then value j else [])) = [] := by
        rw [List.bind_congr (g := fun _ => [])]
        · simp
        · intro k hk
          have hp : p k ≠ true := fun hpk => absent ((ok k).mp hpk ▸ hk)
          simp [hp]
      simp [(ok a).mpr rfl, tailEmpty]
    · have hp : p j ≠ true := fun hpj => h ((ok j).mp hpj)
      have tailMem : a ∈ l := (List.mem_cons.mp mem).resolve_left (Ne.symm h)
      simp [hp, ih tailNodup tailMem]

/-- Write the unique satisfying index in unary. -/
theorem WordTime.uniqueFin (f : ∀ t, Fin (n t) → Bool)
    (count : WordTime x (fun t => marks (n t)))
    (elem : WordTime
      (fun k : (t : I) × Fin (n t) => wordPair (x k.1) (marks k.2.val))
      (fun k => [f k.1 k.2]))
    (a : ∀ t, Fin (n t)) (ok : ∀ t j, f t j = true ↔ j = a t) :
    WordTime x (fun t => marks (a t).val) := by
  let old := fun k : (t : I) × Fin (n t) => x k.1
  let pos := fun k : (t : I) × Fin (n t) => marks k.2.val
  let output (t : I) (j : Fin (n t)) := if f t j then marks j.val else []
  refine (WordTime.rangeBind output count
    (elem.cond (WordTime.snd old pos) (WordTime.fixed _ []))).congr (fun _ => rfl) ?_
  intro t
  exact bind_unique (fun j => marks j.val) (ok t)
    (List.nodup_finRange _) (List.mem_finRange (a t))

#print axioms WordTime.allFin
#print axioms WordTime.anyFin
#print axioms WordTime.uniqueFin

end Andreev.Bit
