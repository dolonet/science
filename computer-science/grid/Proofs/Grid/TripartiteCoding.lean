import Grid.TripartitePartial
import Mathlib.Tactic.Ring

namespace Grid.Tripartite
open Finset
variable {n : ℕ}

def codeWidth (n : ℕ) := n.log2 + 1
abbrev Slots (n : ℕ) := Fin 3 × (Fin (codeWidth n) × Bool)

def label (i : Fin n) (j : Fin (codeWidth n)) : Bool := i.val.testBit j.val

theorem label_inj : Function.Injective (label : Fin n → _) := by
  intro i j e
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < codeWidth n
  · exact congrFun e ⟨t, ht⟩
  · have h := pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (le_of_not_gt ht)
    have hN : n < 2 ^ codeWidth n := Nat.lt_log2_self
    rw [Nat.testBit_eq_false_of_lt ((i.isLt.trans hN).trans_le h),
      Nat.testBit_eq_false_of_lt ((j.isLt.trans hN).trans_le h)]

def blockPoint (part : Fin n → Fin 3) (i : Fin n) (j : Slots n) : Bool :=
  decide (part i = j.1 ∧ label i j.2.1 = j.2.2)

def edgeWord (part : Fin n → Fin 3) (S : Finset (Fin n)) (j : Slots n) : Bool :=
  decide (∃ i ∈ S, blockPoint part i j = true)

def Partite (part : Fin n → Fin 3) (sets : Finset (Finset (Fin n))) : Prop :=
  ∀ S ∈ sets, ∀ i ∈ S, ∀ j ∈ S, part i = part j → i = j

/-- Complementary bit pairs give the same equal-weight separation as
Allender et al., Lemma 3.2, with a direct binary encoding. -/
theorem incidence {part : Fin n → Fin 3} {sets : Finset (Finset (Fin n))}
    (hp : Partite part sets) (S : Finset (Fin n)) (hS : S ∈ sets) (v : Fin n) :
    v ∈ S ↔ Below (blockPoint part v) (edgeWord part S) := by
  constructor
  · intro hv j hj
    exact decide_eq_true ⟨v, hv, hj⟩
  · intro hb
    let j0 : Fin (codeWidth n) := ⟨0, Nat.zero_lt_succ _⟩
    have find (j : Fin (codeWidth n)) :
        ∃ i ∈ S, part i = part v ∧ label i j = label v j := by
      have hx : blockPoint part v (part v, j, label v j) = true := decide_eq_true ⟨rfl, rfl⟩
      have ht := hb _ hx
      obtain ⟨i, hi, h⟩ := decide_eq_true_eq.mp ht
      exact ⟨i, hi, decide_eq_true_eq.mp h⟩
    obtain ⟨i, hi, hpart, _⟩ := find j0
    have matchCode : label i = label v := by
      funext j
      obtain ⟨w, hw, hwp, hwl⟩ := find j
      have hwI := hp S hS w hw i hi (hwp.trans hpart.symm)
      exact hwI ▸ hwl
    exact label_inj matchCode ▸ hi

theorem tripartite_partial {part : Fin n → Fin 3} {sets : Finset (Finset (Fin n))}
    (hp : Partite part sets) (k : ℕ) :
    CoverBudget sets k ↔
      PartialDNF (positive (blockPoint part)) (allowed sets (edgeWord part)) k :=
  partial_from_cover (incidence hp)

theorem compact_table_bound (hn : 0 < n) :
    2 ^ (6 * codeWidth n + 2) ≤ 256 * n ^ 6 := by
  have B : (2 : ℕ) ^ codeWidth n ≤ 2 * n := by
    unfold codeWidth
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hn))
  calc
    2 ^ (6 * codeWidth n + 2) = 4 * (2 ^ codeWidth n) ^ 6 := by
      rw [pow_add, mul_comm 6, pow_mul]
      ring
    _ ≤ 4 * (2 * n) ^ 6 := Nat.mul_le_mul_left _ (pow_le_pow_left (Nat.zero_le _) B _)
    _ = _ := by ring

end Grid.Tripartite
