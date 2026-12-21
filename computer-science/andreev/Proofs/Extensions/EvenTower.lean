import GridPrime
import GridOmega
import GridGamma
import ShortResult

namespace Andreev.Lines

open DG285.Plane

variable {K : Type} [Field K] [Fintype K]

/-- The order alone supplies a tower, without a given basis or subfield. -/
theorem even_tower (p m r : ℕ) [hp : Fact p.Prime] (hm : m ≠ 0) (hr : 2 ≤ r)
    (card : Fintype.card K = (p^m)^(2*r)) :
    Nonempty (Tower (GaloisField p m) K) := by
  have hc : Fintype.card K = p^(m*(2*r)) := by rwa [pow_mul]
  letI : CharP K p := grid_prime p _ hc
  have base := GaloisField.card p m hm
  let e := DG29.subfieldMap p m (2*r) hc
  let σ : K →+* K :=
    { toFun := fun x => x^(p^m)
      map_one' := one_pow _
      map_zero' := zero_pow (pow_ne_zero _ hp.out.ne_zero)
      map_mul' := fun x y => mul_pow x y _
      map_add' := frobenius_add hp.out (CharP.cast_eq_zero K p) }
  obtain ⟨w, moving, square⟩ := grid_omega p m r hm card
  obtain ⟨g, outside⟩ := grid_gamma _ r (Nat.one_lt_pow hm hp.out.one_lt) hr card
  refine ⟨⟨e,σ,?_,?_,w,moving,square,g,outside⟩⟩
  · intro x
    rw [base]
    rfl
  · intro x
    change e x ^ (p^m) = e x
    rw [← map_pow, ← base, FiniteField.pow_card]

theorem even_grid {s n k : ℕ} (p m r : ℕ) [Fact p.Prime] (hm : m ≠ 0) (hr : 2 ≤ r)
    (card : Fintype.card K = (p^m)^(2*r)) (c : DG285.Grid.Circuit n s)
    (big : 8*(s-1) < p^m) (low : p^m*(s-1) ≤ k)
    (gap : 2*s*p^m-s^2+1 ≤ Fintype.card K-k) : Nonempty (Result K c k) := by
  classical
  obtain ⟨t⟩ := even_tower p m r hm hr card
  exact short_grid t c (by rwa [GaloisField.card p m hm]) (by rwa [GaloisField.card p m hm])
    (by rwa [GaloisField.card p m hm])

#print axioms even_tower
#print axioms even_grid

end Andreev.Lines
