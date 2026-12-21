import VerifierSum
import ChainFactors
import HotWord

namespace Andreev.Cuts

open Andreev.Network

variable {V L W K : Type} [Fintype V] [Fintype L] [DecidableEq L] [Fintype W]
  [Field K] [Fintype K] {n m k : ℕ}

def selectBits (e : Fin n ≃ V × L) (y : V → L) (i : Fin n) : Bool := hot y (e i)

theorem select_inj (e : Fin n ≃ V × L) :
    Function.Injective (selectBits e) := by
  intro x y he
  apply hot_injective
  funext z
  simpa only [selectBits, e.apply_symm_apply] using congrFun he (e.symm z)

/-- Relabel the true cells and give weight one to every false cell. -/
theorem select_word (c : RawCircuit n m) (e : Fin n ≃ V × L)
    (w : W → V → L) (inj : Function.Injective w)
    (checks : ∀ a, c.accepted a ↔ ∃ z, a = selectBits e (w z))
    (proj : PositiveImage K k (verifierSum c)) :
    PositiveImage K k (words ℝ w) := by
  classical
  let f (z : W) : {a // c.accepted a} :=
    ⟨selectBits e (w z), (checks _).mpr ⟨z,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun _ _ h => inj (select_inj e (congrArg Subtype.val h))
    · intro a
      obtain ⟨z,hz⟩ := (checks _).mp a.property
      exact ⟨z,Subtype.ext hz.symm⟩
  let g (t : Fin n × Bool) := hotWeight (e t.1) t.2
  have sub := proj.substitute g (fun t => hot_nonneg _ _)
  have relabel : MvPolynomial.eval₂Hom MvPolynomial.C (fun t => asPoly (g t))
      (verifierSum c) = words ℝ w := by
    simp only [verifierSum,words,map_sum,map_prod,MvPolynomial.eval₂Hom_X']
    symm
    apply Fintype.sum_equiv (Equiv.ofBijective f bij)
    intro z
    rw [← hot_prod (w z)]
    symm
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  rwa [relabel] at sub

#print axioms select_inj
#print axioms select_word

end Andreev.Cuts
