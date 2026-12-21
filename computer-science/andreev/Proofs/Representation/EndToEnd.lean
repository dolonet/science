import AtJohnson
import Size
import Concrete
import Gates
import Sign
import Capacity

/-! A single checkable input/output statement. The finite fields with the
stated orders and their embedding are input data, not constructed here. -/
namespace DG285.Plane
open Grid Andreev.Projection
open scoped BigOperators Classical
noncomputable section

attribute [local instance] boundedPolynomialFintype

/-- All input circuits of a given size can use the same numerical
field order. The table itself may depend on the circuit. -/
theorem binary_family {s r : ℕ} (hs : 2 ≤ s) (hr : s ≤ 2^r) :
    ∃ m : ℕ, 8*(s-1) < 2^m ∧ (2^m)^4 ≤ 1048576 * s^4 * (r+1)^2 ∧
    ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K],
      (F →+* K) → (2 : K) = 0 →
      Fintype.card F = 2^m → Fintype.card K = (2^m)^4 →
      ∀ n (c : Circuit n s),
      ∃ T : Representation K K (Deg K) (Fin n) Bool,
        (∀ p x, T.value p x = p.val.eval x) ∧ T.accepts = accepted c ∧
        Symbols T ∧
        ((∃ p : Deg K, ∀ x, T.marked x (p.val.eval x)) ↔ ∃ x, accepted c x) ∧
        Fintype.card {p : Deg K // ∀ x, T.marked x (p.val.eval x)} =
          Fintype.card {x // accepted c x} ∧
        ∀ (R S : Type) [CommSemiring R] [CommSemiring S] (φ : R →+* S),
          MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ)
            (fun cell => T.cellWeight (fun i b => MvPolynomial.X (i,b)) cell.1 cell.2)
            (nisanWigderson K R (johnson (Fintype.card K))) =
          ∑ x : {x // accepted c x}, ∏ i,
            (MvPolynomial.X (i,x.val i) : MvPolynomial (Fin n × Bool) S) := by
  obtain ⟨m, big, margin, cost⟩ := binary_size hs hr
  refine ⟨m,big,cost,?_⟩
  intro F K _ _ _ _ emb two hF hK n c
  let a : Parameters F K s := {
    emb := emb
    p := 2
    m := m
    prime := Nat.prime_two
    characteristic := by simpa using two
    base := hF
    extension := by rw [hF,hK]
    b := m
    upper := hF.le
    large := by rw [hF]; exact big
    margin := by rw [hF]; exact margin
  }
  exact ⟨(fromCircuit a c).rep, (fromCircuit a c).onPoly,
    (fromCircuit a c).onBits, (at_johnson a c).2⟩

#print axioms binary_family
end
end DG285.Plane
