import UseChain
import UsesTime
import CompileRoute

namespace Andreev.Bit

theorem UsesTime.chain {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {n : I → ℕ} {p : ∀ i, PortUses (n i)} (h : UsesTime x p) :
    MatchTime x (fun i => (p i).chain) :=
  ⟨h.size, h.next⟩

theorem PortUses.deliver {d : ℕ} (p : PortUses (portWidth d))
    (S : Fin (portWidth d) → Bool)
    (copy : ∀ i j, p.needs i j → S j = p.chain.network.route d 0 S j)
    {v j} (h : p.needs v j) : p.chain.network.route d 0 S j = S v := by
  simp only [ForwardMatch.routeAll] at copy ⊢
  exact p.chain_value S copy h

theorem PortUses.silent {d : ℕ} (p : PortUses (portWidth d))
    (S : Fin (portWidth d) → Bool) (j : Fin (portWidth d))
    (none : ∀ i, ¬p.needs i j) : p.chain.network.route d 0 S j = false := by
  rw [ForwardMatch.routeAll]
  apply ForwardMatch.answer_of_unmatched
  rintro ⟨i,v,h,_⟩
  exact none v h

#print axioms UsesTime.chain
#print axioms PortUses.deliver
#print axioms PortUses.silent

end Andreev.Bit
