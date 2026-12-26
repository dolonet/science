import Grid.Recovery
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Grid.GreedyCover
open Finset
variable {α : Type} [DecidableEq α]

def score (U S : Finset α) : ℕ := (U ∩ S).card

/-- A deterministic scan using the first rule whose score is maximal. -/
def best (U : Finset α) : List (Finset α) → Finset α
  | [] => ∅
  | S :: C =>
    let R := best U C
    if score U R ≤ score U S then S else R

theorem best_max (U : Finset α) (C : List (Finset α)) :
    ∀ S ∈ C, score U S ≤ score U (best U C) := by
  induction C with
  | nil => simp
  | cons R C ih =>
    intro S h
    rw [best]
    dsimp only
    split
    · rename_i hle
      rcases List.mem_cons.mp h with rfl | hs
      · exact le_rfl
      · exact (ih S hs).trans hle
    · rename_i hgt
      rcases List.mem_cons.mp h with rfl | hs
      · exact (le_of_not_ge hgt)
      · exact ih S hs

theorem best_mem (U : Finset α) (C : List (Finset α)) :
    best U C ∈ C ∨ best U C = ∅ := by
  induction C with
  | nil => exact Or.inr rfl
  | cons S C ih =>
    rw [best]
    dsimp only
    split
    · exact Or.inl (List.mem_cons_self ..)
    · exact ih.imp (List.mem_cons_of_mem S) id

/-- At each step select a rule covering the most currently uncovered rows.
One unit of fuel per input row is enough. -/
def run (C : List (Finset α)) : ℕ → Finset α → List (Finset α)
  | 0, _ => []
  | fuel + 1, U =>
    if U = ∅ then [] else
      let S := best U C
      S :: run C fuel (U \ S)

def Covers (O : Finset (Finset α)) (U : Finset α) : Prop :=
  ∀ x ∈ U, ∃ S ∈ O, x ∈ S

private theorem score_bound {U : Finset α} {O : Finset (Finset α)}
    {C : List (Finset α)} (hO : Covers O U) (hC : ∀ S ∈ O, S ∈ C) :
    U.card ≤ O.card * score U (best U C) := by
  have sub : U ⊆ O.biUnion (fun S => U ∩ S) := by
    intro x hx
    obtain ⟨S, hS, h⟩ := hO x hx
    exact mem_biUnion.mpr ⟨S, hS, mem_inter.mpr ⟨hx, h⟩⟩
  calc
    U.card ≤ (O.biUnion (fun S => U ∩ S)).card := card_le_card sub
    _ ≤ ∑ S ∈ O, score U S := card_biUnion_le
    _ ≤ ∑ _S ∈ O, score U (best U C) := sum_le_sum (fun S hS => best_max U C S (hC S hS))
    _ = _ := sum_const_nat (fun _ _ => rfl)

private theorem score_split (U S : Finset α) : (U \ S).card + score U S = U.card := by
  have hd : U \ (U ∩ S) = U \ S := by
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  simpa only [hd] using card_sdiff_add_card_eq_card (inter_subset_left U S)

private theorem harmonic_drop {m n : ℕ} (hmn : m ≤ n) :
    ((n - m : ℕ) : ℚ) / n ≤ harmonic n - harmonic m := by
  let f := fun i : ℕ => ((i + 1 : ℕ) : ℚ)⁻¹
  have hs : range m ⊆ range n := range_mono hmn
  have split := sum_sdiff (f := f) hs
  have hc : (range n \ range m).card = n - m := by rw [card_sdiff hs, card_range, card_range]
  have hbound : (∑ _i ∈ range n \ range m, (↑n : ℚ)⁻¹) ≤ ∑ i ∈ range n \ range m, f i := by
    apply sum_le_sum
    intro i hi
    have hlt : i < n := mem_range.mp (mem_sdiff.mp hi).1
    have he : (((i + 1 : ℕ) : ℚ)) ≤ n := by exact_mod_cast hlt
    exact inv_le_inv_of_le (by exact_mod_cast Nat.zero_lt_succ i) he
  rw [sum_const, nsmul_eq_mul, hc, ← div_eq_mul_inv] at hbound
  change _ ≤ (∑ i ∈ range n, f i) - ∑ i ∈ range m, f i
  linarith only [hbound, split]

private theorem harmonic_step {U S : Finset α} {k : ℕ} (hn : 0 < U.card)
    (hcount : U.card ≤ k * score U S) :
    1 ≤ (k : ℚ) * (harmonic U.card - harmonic (U \ S).card) := by
  have split := score_split U S
  have hd := harmonic_drop (show (U \ S).card ≤ U.card by omega)
  have he : U.card - (U \ S).card = score U S := by omega
  rw [he] at hd
  calc
    1 ≤ (k : ℚ) * ((score U S : ℚ) / U.card) := by
      have hQ : (0 : ℚ) < U.card := by exact_mod_cast hn
      rw [← mul_div_assoc, le_div_iff hQ, one_mul]
      exact_mod_cast hcount
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)

/-- The greedy run covers all input rows and costs at most the harmonic multiple of any cover. -/
theorem run_bound (C : List (Finset α)) (O : Finset (Finset α))
    (hC : ∀ S ∈ O, S ∈ C) (fuel : ℕ) (U : Finset α)
    (hfuel : U.card ≤ fuel) (hO : Covers O U) :
    (∀ S ∈ run C fuel U, S ∈ C) ∧
    (∀ x ∈ U, ∃ S ∈ run C fuel U, x ∈ S) ∧
    (run C fuel U).length ≤ U.card ∧
    ((run C fuel U).length : ℚ) ≤ O.card * harmonic U.card := by
  induction fuel generalizing U with
  | zero =>
    have he : U = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    subst U
    simp [run, harmonic_zero]
  | succ fuel ih =>
    by_cases he : U = ∅
    · subst U
      simp [run, harmonic_zero]
    · have hpos : 0 < U.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
      let S := best U C
      have count : U.card ≤ O.card * score U S := score_bound hO hC
      have spos : 0 < score U S := by
        by_contra no
        have hz : score U S = 0 := by omega
        rw [hz, Nat.mul_zero] at count
        omega
      have hS : S ∈ C := by
        rcases best_mem U C with hm | hz
        · exact hm
        · have e : score U S = 0 := by
            change score U (best U C) = 0
            simp [hz, score]
          omega
      have split := score_split U S
      have hdown : (U \ S).card ≤ fuel := by omega
      have cover : Covers O (U \ S) := fun x hx => hO x (mem_sdiff.mp hx).1
      obtain ⟨good, covers, length, cost⟩ := ih (U \ S) hdown cover
      rw [run, if_neg he]
      change (∀ R ∈ S :: run C fuel (U \ S), R ∈ C) ∧
        (∀ x ∈ U, ∃ R ∈ S :: run C fuel (U \ S), x ∈ R) ∧
        (S :: run C fuel (U \ S)).length ≤ U.card ∧
        ((S :: run C fuel (U \ S)).length : ℚ) ≤ O.card * harmonic U.card
      refine ⟨?_, ?_, by simp only [List.length_cons]; omega, ?_⟩
      · intro R hR
        rcases List.mem_cons.mp hR with rfl | ht
        · exact hS
        · exact good R ht
      · intro x hx
        by_cases hxS : x ∈ S
        · exact ⟨S, List.mem_cons_self .., hxS⟩
        · obtain ⟨R, hR, h⟩ := covers x (mem_sdiff.mpr ⟨hx, hxS⟩)
          exact ⟨R, List.mem_cons_of_mem _ hR, h⟩
      · have charge := harmonic_step hpos count
        simp only [List.length_cons, Nat.cast_succ]
        linarith only [cost, charge]

theorem run_empty (C : List (Finset α)) (fuel : ℕ) : run C fuel ∅ = [] := by
  cases fuel <;> simp [run]

end Grid.GreedyCover
