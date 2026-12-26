import Grid.FiniteLowerInterface

/-! A compiled call runs on a fixed group of stacks. The input is consumed,
the answer is written to its destination, and the other allocated
stacks return to empty. The caller retains all disjoint stacks. -/
namespace Grid.FiniteLower
open FiniteProgram ApproxRun

variable {α β : Type} [a : Data α] [b : Data β] {f : α → β} {k : ℕ}

theorem Implementation.invoke (p : Implementation f) (g : Fin (p.extra+2) ↪ Fin k)
    (x : α) (s : Ports k) (h0 : s.stack (g 0) = encode a x)
    (he : ∀ j, j ≠ 0 → s.stack (g j) = []) :
    ∃ n ≤ p.factor*(width x+1)^p.exponent,
      (p.code.embed g).Run n s () ((s.write (g 0) []).write (g 1) (encode b (f x))) := by
  obtain ⟨n,hn,H⟩ := p.runs x s.input s.output
  have ha : Memory.Agrees g (startStack p.extra a x) s.stack := by
    intro j
    by_cases hj : j = 0
    · subst j; simpa only [startStack,Memory.write_same] using h0
    · simpa only [startStack,Memory.write_other _ hj] using he j hj
  obtain ⟨t,hT,hA,hP⟩ := p.code.embed_run g H s.stack ha
  have Hm : t = ((s.stack.write (g 0) []).write (g 1) (encode b (f x))) := by
    funext j
    by_cases hj : ∃ q, g q = j
    · obtain ⟨q,rfl⟩ := hj
      rw [hA]
      by_cases hq : q = 1
      · subst q; simp [endStack]
      · simp only [endStack,Memory.write_other _ hq,Memory.write_other _ (show g q ≠ g 1 from fun H => hq (g.injective H))]
        by_cases hq0 : q = 0
        · subst q; simp
        · rw [Memory.write_other _ (show g q ≠ g 0 from fun H => hq0 (g.injective H)),he q hq0]
    · have hJ (q : Fin (p.extra+2)) : g q ≠ j := fun eq => hj ⟨q,eq⟩
      rw [hP j hJ,Memory.write_other _ (hJ 1).symm,Memory.write_other _ (hJ 0).symm]
  subst t
  exact ⟨n,hn,by cases s; exact hT⟩

def Implementation.congr {q : α → β} (p : Implementation f) (h : ∀ x, f x = q x) :
    Implementation q :=
  { p with runs := fun x u o => by simpa only [← h x] using p.runs x u o }

end Grid.FiniteLower
