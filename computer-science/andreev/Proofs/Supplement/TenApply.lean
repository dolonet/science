import TenWindow
import NonprimeTheorem
import FixedTheorem

namespace Andreev.Nonprime

open Andreev.Bit Andreev.Network

/-- The nonprime window supplies the universal catalogue, and on cubes
the fixed-characteristic trace construction itself already fits. -/
theorem ten_apply :
    ∃ (u v : UniversalFamily) (N : ℕ), ∀ q : ℕ, N ≤ q →
      ∃ s : CircuitSize, s.val = tenSize q ∧
        ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = q →
        ∀ (p : ℕ) [Fact p.Prime],
        (∀ h : ℕ, 2 ≤ h → q = p^h →
          Nonempty (ReadableTable K (q-tenGap q) (u.circuit s).accepted)) ∧
        (q = p^3 → Nonempty (ReadableTable K (q-tenGap q) (v.circuit s).accepted)) := by
  obtain ⟨u,C,c,hC,_,_,lift,_⟩ := nonprime_theorem
  obtain ⟨v,B,hB,_,fixed,_⟩ := characteristic_bound
  obtain ⟨N,first⟩ := ten_window hC
  obtain ⟨M,second⟩ := ten_window (show (0:ℝ) < B by exact_mod_cast hB)
  refine ⟨u,v,max N M,?_⟩
  intro q hq
  obtain ⟨hs,_,_,below,_,_,room,_⟩ := first q ((max_le_iff.mp hq).1)
  let s : CircuitSize := ⟨tenSize q,hs⟩
  refine ⟨s,rfl,?_⟩
  intro K _ _ card p prime
  constructor
  · intro h hh eq
    apply (lift K p h hh (card.trans eq) (q-tenGap q)).2 s
    rw [card]
    exact room h c
  · intro eq
    obtain ⟨_,_,_,_,_,_,_,extra⟩ := second q ((max_le_iff.mp hq).2)
    apply (fixed K p 3 (by decide) (card.trans eq) (q-tenGap q) (below.trans_eq card.symm)).2 s
    rw [card,mul_assoc]
    exact extra p prime.out.two_le eq

#print axioms ten_apply

end Andreev.Nonprime
