import Grid.FixedCookSource

/-! Compact variable identifiers in binary. The number of stored
identifiers is governed by the list of occurrences, even with gaps. -/
namespace Grid.FixedMatching
open MatchCost FiniteProgram FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]

def place (a : ℕ) (xs : List ℕ) :=
  if xs.any (fun x => decide (x = a)) then xs
  else xs.filter (fun x => !decide (a ≤ x)) ++ a :: xs.filter (fun x => decide (a ≤ x))

theorem partition_size (p : ℕ → Bool) (xs : List ℕ) :
    width (xs.filter fun x => !p x) + width (xs.filter p) = width xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_false,if_true,cons_width] <;> omega

theorem inserted (a : ℕ) (xs : List ℕ) (h : List.Sorted (· ≤ ·) xs) :
    xs.filter (fun x => !decide (a ≤ x)) ++ a :: xs.filter (fun x => decide (a ≤ x)) =
      List.orderedInsert (· ≤ ·) a xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hh := List.sorted_cons.mp h
    by_cases hab : a ≤ b
    · have hp : ∀ x ∈ xs, a ≤ x := fun x hx => hab.trans (hh.1 x hx)
      have ht : xs.filter (fun x => decide (a ≤ x)) = xs :=
        List.filter_eq_self.mpr fun x hx => decide_eq_true (hp x hx)
      have hf : xs.filter (fun x => !decide (a ≤ x)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        have hx := List.mem_filter.mp hx
        simp [hp x hx.1] at hx
      simp [List.orderedInsert,hab,ht,hf]
    · simpa [List.orderedInsert,hab] using congrArg (List.cons b) (ih hh.2)

theorem place_size (a : ℕ) (s : List ℕ) : width (place a s) ≤ width s + (width a + 1) := by
  unfold place
  split
  · exact Nat.le_add_right _ _
  · suffices hh : ∀ p : ℕ → Bool, width ((s.filter (fun y => !p y)) ++ a :: s.filter p) ≤
        width s + (width a + 1) from hh (fun y => decide (a ≤ y))
    intro p; rw [width_append,cons_width,← partition_size p s]; omega

theorem compact_code {l : α → List ℕ} (hl : Realized l) :
    Realized (fun x => (compact (l x)).1) := by
  let v (z : α × ℕ × List ℕ) := place z.2.1 z.2.2
  have p : Realized (fun z : (α × ℕ × List ℕ) × ℕ => decide (z.1.2.1 ≤ z.2)) :=
    fst.right.left.le snd
  have hv : Realized v := (snd.right.any (snd.eqNum fst.right.left)).branch snd.right
    ((snd.right.filter p.not).append (snd.left.cons (snd.right.filter p)))
  have inc : Increments v 1 1 := by
    intro x a s
    simp only [v,one_mul,pow_one]
    exact (place_size a s).trans (by omega)
  apply (hl.foldr (const []) hv inc).congr
  intro x; induction l x with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldr_cons,ih]
    simp only [v,place,compact,List.any_eq_true,decide_eq_true_eq,exists_eq_right,
      inserted a _ (compact_sorted xs)]
    by_cases h : a ∈ (compact xs).1 <;> simp [h]

end Grid.FixedMatching
