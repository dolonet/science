import TraceJoin

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Algebra Bit (K i)]
  {k : ∀ i, Numbering (K i)} {cap s : I → ℕ} {num : Numbering Bit}
  {p : I → Prop}

/-- The two branches may use different switch types. Select the entire
solution first so every operation on a given input uses the same branch. -/
theorem TraceOrder.pick (test : WordTime x (fun i => [truthBit (p i)]))
    (Q : ∀ i, TraceSolution (K i) (s i) (cap i) → Prop)
    (yes : ∃ r : ∀ i : {i // p i}, TraceSolution (K i.val) (s i.val) (cap i.val),
      TraceOrder (fun i : {i // p i} => x i.val) (fun i => k i.val) num r ∧
        ∀ i, Q i.val (r i))
    (no : ∃ r : ∀ i : {i // ¬p i}, TraceSolution (K i.val) (s i.val) (cap i.val),
      TraceOrder (fun i : {i // ¬p i} => x i.val) (fun i => k i.val) num r ∧
        ∀ i, Q i.val (r i)) :
    ∃ r : ∀ i, TraceSolution (K i) (s i) (cap i), TraceOrder x k num r ∧ ∀ i, Q i (r i) := by
  classical
  obtain ⟨a, ta, qa⟩ := yes
  obtain ⟨b, tb, qb⟩ := no
  let r (i : I) : TraceSolution (K i) (s i) (cap i) := if h : p i then a ⟨i,h⟩ else b ⟨i,h⟩
  have yr : (fun i : {i // p i} => r i.val) = a := funext fun i => dif_pos i.property
  have nr : (fun i : {i // ¬p i} => r i.val) = b := funext fun i => dif_neg i.property
  refine ⟨r, TraceOrder.cases test ?_ ?_, ?_⟩
  · rw [yr]
    exact ta
  · rw [nr]
    exact tb
  · intro i
    by_cases h : p i
    · exact (congrFun yr ⟨i,h⟩).symm ▸ qa ⟨i,h⟩
    · exact (congrFun nr ⟨i,h⟩).symm ▸ qb ⟨i,h⟩

#print axioms TraceOrder.pick

end Andreev.Bit
