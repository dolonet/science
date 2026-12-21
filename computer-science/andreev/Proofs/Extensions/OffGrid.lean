import GridRows

namespace Andreev.Lines
open DG285.Plane Polynomial
open scoped Classical

theorem extend_lists {F K : Type} [Field F] [Fintype F] [Field K] {s n : ℕ}
    (t : Tower F K) (z : Scheme F s) (c : DG285.Grid.Circuit n s) (p : K[X])
    (covered : ∀ a b, ((∃ i, a = z.A i) ∨ ∃ j, b = z.B j) →
      p.eval (t.pt a b) ∈ lists t z c (t.pt a b))
    (pairs : ∀ a b, ∃ u v, p.eval (t.pt a b) = t.pair u v) :
    ∀ x ∈ rows t, p.eval x ∈ lists t z c x := by
  intro x hx
  obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_map.mp hx
  by_cases onLine : (∃ i, a = z.A i) ∨ ∃ j, b = z.B j
  · exact covered a b onLine
  · obtain ⟨u,v,hy⟩ := pairs a b
    refine ⟨a,b,u,v,rfl,hy,?_,?_,?_⟩
    · intro i ha
      exact (onLine (Or.inl ⟨i,ha⟩)).elim
    · intro j hb
      exact (onLine (Or.inr ⟨j,hb⟩)).elim
    · intro i _ ha
      exact (onLine (Or.inl ⟨i,ha⟩)).elim

theorem listed_pair {F K : Type} [Field F] [Fintype F] [Field K] {s n : ℕ}
    (t : Tower F K) (z : Scheme F s) (c : DG285.Grid.Circuit n s) {x y : K}
    (h : y ∈ lists t z c x) : ∃ a b u v, x = t.pt a b ∧ y = t.pair u v := by
  obtain ⟨a,b,u,v,hx,hy,_⟩ := h
  exact ⟨a,b,u,v,hx,hy⟩

end Andreev.Lines

#print axioms Andreev.Lines.extend_lists
#print axioms Andreev.Lines.listed_pair
