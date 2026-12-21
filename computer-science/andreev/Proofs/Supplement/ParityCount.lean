import ActiveBits
import PinCount

namespace Andreev.Modular

variable {K : Type} [Field K] [Fintype K] {n k H : ℕ}

def Copies (T : K × K → Literal n) (H : ℕ) :=
  ∀ i b, Fintype.card {u : K × K // T u = .inr (i,b)} ≤ H

theorem parity_count {T : K × K → Literal (n+1)} (test : TestsEven T k)
    (pos : 1 ≤ H) (bound : Copies T H) : 2^n ≤ (2*H)^(k+1) := by
  classical
  by_cases hk : k+1 ≤ n+1
  · obtain ⟨f,row,hr,hit⟩ := even_choice test
    let j := Fin.castLE hk
    let cell (i : Fin (k+1)) (b : Bool) := Finset.univ.filter (fun u => T u = .inr (j i,b))
    let pool (i : Fin (k+1)) := cell i false ∪ cell i true
    have small (i : Fin (k+1)) : (pool i).card ≤ 2*H := by
      have h (b : Bool) : (cell i b).card ≤ H := by
        dsimp only [cell]
        rw [← Fintype.card_subtype]
        exact bound (j i) b
      exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (h false) (h true)).trans
        (by omega))
    rw [← parity_card n]
    refine pin_count f pool small (fun z i => row z (j i))
      (fun z => (hr z).comp (Fin.castLE_injective hk)) ?_
    intro z i
    simp only [pool,cell,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,hit]
    cases z.val (j i) <;> simp
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ k+1)).trans
      (Nat.pow_le_pow_left (by omega) _)

theorem one_copy {T : K × K → Literal (n+1)} (test : TestsEven T k)
    (bound : Copies T 1) : n ≤ k+1 := by
  have h := parity_count test (le_refl 1) bound
  simp only [mul_one] at h
  by_contra! hh
  exact (Nat.not_lt_of_ge h) (Nat.pow_lt_pow_right (by decide : 1 < 2) hh)

#print axioms parity_count
#print axioms one_copy

end Andreev.Modular
