import KeepPadding

namespace Andreev.Bit

open Polynomial Andreev.Trace

/-- At each row, test the trace of the candidate value after applying the multiplier. -/
def linearAllowed {K : Type} [Field K] (p h : ℕ) (C M : K[X]) (y : K) : Set K :=
  {z | C.eval y ≠ 0 → tr p h (M.eval y * z / C.eval y ^ p) = 0}

/-- Pad a family with an exact row test using specified roots disjoint from the tested rows. -/
theorem exact_linear_padding {K T : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h k D : ℕ} (C M : K[X]) (x : T → K) (U Z : Finset K)
    (rows : ∀ t, x t ∈ U) (disjoint : Disjoint U Z) (cap : k = Z.card + D)
    (test : ∀ P : K[X], P.natDegree ≤ D →
      (Pass p h C (M * P) ↔ ∀ a ∈ U, P.eval a ∈ linearAllowed p h C M a)) :
    ∃ e : {P : K[X] // P.natDegree ≤ D ∧ Pass p h C (M * P)} ≃
      {P : K[X] // P.natDegree ≤ k ∧ ∀ z, P.eval z ∈ paddedRow U Z (linearAllowed p h C M) z},
      (∀ P t, (e P).val.eval (x t) / (rootProduct Z).eval (x t) = P.val.eval (x t)) ∧
        ∀ P, (e P).val = rootProduct Z * P.val := by
  subst k
  let restrict := Equiv.subtypeEquivRight (fun P : K[X] => show
    P.natDegree ≤ D ∧ Pass p h C (M * P) ↔ Old U (linearAllowed p h C M) D P from by
    constructor
    · rintro ⟨hd, hp⟩
      exact ⟨hd, (test P hd).mp hp⟩
    · rintro ⟨hd, hp⟩
      exact ⟨hd, (test P hd).mpr hp⟩)
  let e := restrict.trans (paddingEquiv U Z disjoint (linearAllowed p h C M) D)
  refine ⟨e, ?_, fun _ => rfl⟩
  intro P t
  have hn : (rootProduct Z).eval (x t) ≠ 0 := fun hz =>
    Finset.disjoint_left.mp disjoint (rows t) ((eval_rootProduct_eq_zero_iff Z (x t)).mp hz)
  change (rootProduct Z * P.val).eval (x t) / (rootProduct Z).eval (x t) = P.val.eval (x t)
  rw [eval_mul, mul_div_cancel_left₀ _ hn]

#print axioms linearAllowed
#print axioms exact_linear_padding

end Andreev.Bit
