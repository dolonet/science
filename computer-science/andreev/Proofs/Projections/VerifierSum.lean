import RawCircuit
import WordMonomials

namespace Andreev.Cuts

open Andreev.Network

variable {n m : ℕ}

noncomputable def verifierSum (c : RawCircuit n m) : MvPolynomial (Fin n × Bool) ℝ := by
  classical
  exact words ℝ (fun x : {x // c.accepted x} => x.val)

/-- At this order and cap, each verifier can use its own nonnegative projection. -/
def RealizesAll (K : Type) [Field K] [Fintype K] (k s : ℕ) :=
  ∀ {i a : ℕ} (c : RawCircuit i a), a ≤ s → PositiveImage K k (verifierSum c)

theorem RealizesAll.smaller {K : Type} [Field K] [Fintype K] {k s t : ℕ}
    (h : RealizesAll K k s) (ht : t ≤ s) : RealizesAll K k t :=
  fun c hc => h c (hc.trans ht)

#print axioms verifierSum
#print axioms RealizesAll.smaller

end Andreev.Cuts
