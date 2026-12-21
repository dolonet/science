import NineSpan
import JumpRank

namespace Andreev.Trace.Nine

open Polynomial Andreev.CubicFiber FiniteDimensional

abbrev Space := (⊤ : Submodule (ZMod 3) (Bool → Fin 1 → ZMod 3))

theorem dimension : finrank (ZMod 3) Space = 2 := by
  rw [finrank_top,finrank_pi_fintype]
  simp [finrank_pi]

theorem two_rows {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra (ZMod 3) K]
    (hq : Fintype.card K = 3^9) (x : Bool → K)
    (hn : ∀ t, x t ≠ 0) (ho : ∀ t, x t ≠ 1)
    (hi : Function.Injective (fun t => phi 1 (x t))) :
    Nonempty (Jump.Core 3 9 15 x Space) := by
  have hx : Function.Injective x := fun _ _ e => hi (congrArg (phi 1) e)
  obtain ⟨η,ℓ,hs,he⟩ := read_map (p := 3) (h := 9) (u := 1) hq (by decide)
  have span (S : Finset K[X]) (h : S.card < finrank (ZMod 3) Space) :
      Submodule.span (ZMod 3) (Fraction.col '' {z : Fraction x ℓ Space | z.q ∉ S}) = Space := by
    apply full_span x hn ho hi ℓ hs S
    rw [dimension] at h
    rw [hq,Fintype.card_bool]
    omega
  obtain ⟨f,hf,g,hg⟩ := greedy_basis Space Fraction.q Fraction.col span
  exact Jump.from_basis x hx Space (fun _ => Submodule.mem_top) (by rw [dimension]; decide)
    hq (by decide) (by rw [dimension,Fintype.card_bool]; decide)
    (by rw [dimension,Fintype.card_bool]) η ℓ he f hf g hg

#print axioms Andreev.Trace.Nine.dimension
#print axioms Andreev.Trace.Nine.two_rows

end Andreev.Trace.Nine
