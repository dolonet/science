import ParityMatrix
import ParityEndpoint

namespace DG29.Literal
open Specialize DG285 DG285.Plane
variable (K : Type) [Field K] [Fintype K] [CharP K 2] {n : ℕ}

/-- An exact test, including the strict boundary and n=2. -/
theorem johnson_parity (hn : 2 ≤ n) :
    let q := Fintype.card K
    (∃ S : K → K → Cell (Fin n), Width S 1 ∧ ComputesEven S (johnson q)) ↔
      q^(4*(n-2)^2) < 2^q := by
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have ht := third _ hq
  have hr : johnson q + 2 ≤ Fintype.card K := by change _ ≤ q; omega
  change _ ↔ strictCap q (n-2)
  rw [exact_below_end K hn hr]
  constructor
  · intro h
    exact (Nat.pow_le_pow_right (by omega : 0 < q)
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h 2))).trans_lt (maximal hq).1
  · exact (maximal hq).2 _

/-- For at least three input bits, the upper endpoint is also necessary. -/
theorem parity_exact {k : ℕ} (hn : 3 ≤ n) :
    (∃ S : K → K → Cell (Fin n), Width S 1 ∧ ComputesEven S k) ↔
      n-2 ≤ k ∧ k+2 ≤ Fintype.card K := by
  constructor
  · rintro ⟨S,hw,hy⟩
    refine ⟨by simpa only [Fintype.card_fin] using once_lower S hw hy,?_⟩
    by_contra! h
    have h' := endpoint_lower S hw hy (by omega) (by omega)
    exact (not_lt.mpr h') (Nat.one_lt_pow (by omega) (by decide))
  · rintro ⟨hk,hq⟩
    exact once_upper K (by omega) hk hq

#print axioms johnson_parity
#print axioms parity_exact
end DG29.Literal
