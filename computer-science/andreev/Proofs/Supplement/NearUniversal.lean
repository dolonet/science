import NearReadable
import UniversalBounds
import SwitchRows

namespace Andreev.NearTable

open Andreev.Bit Andreev.Network

/-- An arbitrary predicate is allowed in the additional row. All the
bit rows have two symbols, including those used as switches. -/
theorem singleton_table {K : Type} [Field K] [Fintype K] [CharP K 2]
    {n : ℕ} (card : Fintype.card K = 2^n) (p : (Fin n → Bool) → Prop) :
    ∃ t : ReadableTable K (Fintype.card K - 2) p,
      (∀ i b, (t.symbols i b).card = 1) ∧
      (∀ i, 1 < n → ∃ z, t.matrix (t.address i) z = false) := by
  classical
  obtain ⟨l⟩ := layout K card
  obtain ⟨t,_,_,one⟩ := l.readable p
  refine ⟨t,fun i b => by rw [one,Finset.card_singleton],?_⟩
  intro i big
  by_contra! h
  have covers : (Finset.univ : Finset K) ⊆ t.symbols i false ∪ t.symbols i true := by
    intro z _
    rw [Finset.mem_union,← t.partition]
    simpa using h z
  have size := (Finset.card_le_card covers).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ,one,one,Finset.card_singleton,Finset.card_singleton,card] at size
  exact (not_le_of_gt (show 2 < 2 ^ n by have := Nat.lt_two_pow n; omega)) size

/-- One table works before choosing the program. The exponent of the
field order is between s(log s + 1) and 210 s(log s + 1) with integer logs. -/
theorem without_coverage (u : UniversalFamily) (s : CircuitSize) :
    let b := programCount s
    s.val * (Nat.log 2 s.val + 1) ≤ b + s.val ∧
    b + s.val ≤ 210 * (s.val * (Nat.log 2 s.val + 1)) ∧
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2),
      Fintype.card K = 2 ^ (b + s.val) ∧
      ∃ t : ReadableTable K (Fintype.card K - 2) (u.circuit s).accepted,
        (∀ i a, (t.symbols i a).card = 1) ∧
        (∀ j : Fin b, ∃ z, t.matrix (t.address (Fin.castAdd s.val j)) z = false) ∧
        ∀ σ : Fin b → Bool, ∀ i a, ((t.programmed σ).symbols i a).card = 1 := by
  have low := programCount_lower s
  have high := u.count s
  have size : s.val ≤ s.val * (Nat.log 2 s.val + 1) := Nat.le_mul_of_pos_right _ (by omega)
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  obtain ⟨K,_,_,_,card⟩ := binary_field_exists
    (by omega : 0 < programCount s + s.val)
  obtain ⟨t,one,gap⟩ := singleton_table card (u.circuit s).accepted
  exact ⟨K,inferInstance,inferInstance,inferInstance,card,t,one,
    fun j => gap _ (by omega),fun _ i a => one (Fin.natAdd _ i) a⟩

#print axioms Andreev.NearTable.singleton_table
#print axioms Andreev.NearTable.without_coverage

end Andreev.NearTable
