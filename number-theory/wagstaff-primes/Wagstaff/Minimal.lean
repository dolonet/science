module

public import Wagstaff.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

namespace Wagstaff

/-- At each position replace an omitted weight by the cutoff `c`.
Whether that position was chosen or omitted, the resulting contribution
is at most the maximum of the weight and the cutoff. -/
theorem sublist_product_bound {chosen weights : List ℕ}
    (h : chosen.Sublist weights) (c : ℕ) :
    chosen.prod * c ^ weights.length ≤
      c ^ chosen.length * (weights.map (max c)).prod := by
  induction h with
  | slnil => simp
  | cons x _ ih =>
    simp only [List.length_cons, Nat.pow_succ, List.map_cons, List.prod_cons]
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul (Nat.le_max_left c x) ih
  | cons_cons x _ ih =>
    simp only [List.length_cons, Nat.pow_succ, List.map_cons, List.prod_cons]
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul (Nat.mul_le_mul_right c (Nat.le_max_right c x)) ih

/-- A numerical certificate bounds the product of every selection of at most
`m` entries. `Subperm` allows arbitrary order while respecting multiplicities. -/
theorem selection_product_bound {weights chosen : List ℕ} {m c bound : ℕ}
    (hc : 0 < c)
    (cert : c ^ m * (weights.map (max c)).prod ≤ bound * c ^ weights.length)
    (h : chosen.Subperm weights) (hs : chosen.length ≤ m) : chosen.prod ≤ bound := by
  obtain ⟨xs, eqv, sub⟩ := h
  rw [← eqv.prod_eq]
  have hx : xs.length ≤ m := eqv.length_eq.trans_le hs
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hc : 0 < c ^ weights.length)
  exact (sublist_product_bound sub c).trans
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc hx)).trans cert)

/-- The first `k` odd weights, together with the compulsory factor 2,
clear the cubic threshold. Every smaller selection fails it. -/
def MinimalEven (N k : ℕ) (weights : List ℕ) : Prop :=
  (weights.take k).length = k ∧
  N < (2 * (weights.take k).prod) ^ 3 ∧
  ∀ chosen : List ℕ, chosen.Subperm weights → chosen.length < k →
    (2 * chosen.prod) ^ 3 ≤ N

/-- Verify a shortest even selection using the product of the preceding
prefix as an upper bound on all smaller selections. -/
theorem minimal_even_of_cutoff {N k : ℕ} {weights : List ℕ} (c : ℕ)
    (hc : 0 < c) (hk : k ≤ weights.length)
    (cert : c ^ (k - 1) * (weights.map (max c)).prod ≤
      (weights.take (k - 1)).prod * c ^ weights.length)
    (prev : (2 * (weights.take (k - 1)).prod) ^ 3 ≤ N)
    (next : N < (2 * (weights.take k).prod) ^ 3) : MinimalEven N k weights := by
  refine ⟨List.length_take_of_le hk, next, ?_⟩
  intro chosen h hs
  have bound := selection_product_bound hc cert h (by omega)
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 bound) 3).trans prev

/-- Exact, coprime split of `N-1` with an even factored part above the cubic
threshold. The last three parameters record the BLS remainder, quotient
and discriminant modulo `m`. The positivity test avoids truncated subtraction. -/
def SplitResidues (N F m r u d : ℕ) : Prop :=
  let R := (N - 1) / F
  let a := R % (2 * F)
  let b := R / (2 * F)
  F ∣ N - 1 ∧ F.gcd R = 1 ∧ F % 2 = 0 ∧ N < F ^ 3 ∧
  8 * b < a ^ 2 ∧ a % m = r ∧ b % m = u ∧ (a ^ 2 - 8 * b) % m = d ∧
  0 < m ∧ ∀ z : Fin m, z.val ^ 2 % m ≠ d

/-- Turn the finite residue check into the exclusion used in the BLS criterion. -/
theorem SplitResidues.nonsquare {N F m r u d : ℕ} (h : SplitResidues N F m r u d) :
    let R := (N - 1) / F
    ∀ z : ℕ, (R % (2 * F)) ^ 2 ≠ z ^ 2 + 8 * (R / (2 * F)) := by
  intro R z he
  obtain ⟨_, _, _, _, _, _, _, hd, hm, hn⟩ := h
  apply hn ⟨z % m, Nat.mod_lt _ hm⟩
  rw [← hd, he, Nat.add_sub_cancel, Nat.pow_mod z]

end Wagstaff
