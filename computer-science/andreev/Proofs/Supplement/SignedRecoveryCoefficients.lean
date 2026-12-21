import SignedRecovery

namespace DG285.SignedRecovery
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

/-- The arithmetic kernel takes the coefficient vector as a function, so
it can use any computable representation of field elements. -/
def sumHigherTerms {A : Type*} [AddCommMonoid A] [Mul A] (coeff : ℕ → A) (n j : ℕ) : A :=
  ∑ i ∈ Finset.range (n + j + 1),
    if j < i ∧ j < n + j - i then coeff i * coeff (n + j - i) else 0

private theorem sumHigherTerms_eq_antidiagonal {A : Type*} [AddCommMonoid A] [Mul A]
    (coeff : ℕ → A) (n j : ℕ) :
    sumHigherTerms coeff n j =
      ∑ ij ∈ (Finset.antidiagonal (n + j)).filter (fun ij => j < ij.1 ∧ j < ij.2),
        coeff ij.1 * coeff ij.2 := by
  unfold sumHigherTerms
  rw [Finset.sum_filter]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => if j < a ∧ j < b then coeff a * coeff b else 0) (n + j)).symm

/-- At step j, only coefficients of the putative root with indices above j
enter the known sum. -/
noncomputable def higherTerms (U : K[X]) (n j : ℕ) : K :=
  sumHigherTerms U.coeff n j

private theorem coeff_square_step (U : K[X]) (n j : ℕ)
    (hn : U.natDegree = n) (hj : j < n) :
    (U ^ 2).coeff (n + j) = 2 * U.leadingCoeff * U.coeff j + higherTerms U n j := by
  let pairs : Finset (ℕ × ℕ) := Finset.antidiagonal (n + j)
  let summand : ℕ × ℕ → K := fun ij => U.coeff ij.1 * U.coeff ij.2
  have ha : (n, j) ∈ pairs := Finset.mem_antidiagonal.mpr rfl
  have hb : (j, n) ∈ pairs.erase (n, j) := by
    refine Finset.mem_erase.mpr ⟨fun h => (Nat.ne_of_lt hj) (congrArg Prod.fst h), ?_⟩
    exact Finset.mem_antidiagonal.mpr (Nat.add_comm _ _)
  have he : higherTerms U n j = ∑ ij ∈ (pairs.erase (n, j)).erase (j, n), summand ij := by
    unfold higherTerms
    rw [sumHigherTerms_eq_antidiagonal]
    change (∑ ij ∈ pairs.filter (fun ij => j < ij.1 ∧ j < ij.2), summand ij) = _
    apply Finset.sum_subset
    · intro ij hij
      obtain ⟨hm, h1, h2⟩ := Finset.mem_filter.mp hij
      exact Finset.mem_erase.mpr ⟨(fun h => by simp [h] at h1),
        Finset.mem_erase.mpr ⟨(fun h => by simp [h] at h2), hm⟩⟩
    · intro ij hij hout
      obtain ⟨hb', ha', hp⟩ := Finset.mem_erase.mp hij |>.imp_right Finset.mem_erase.mp
      have hsum : ij.1 + ij.2 = n + j := Finset.mem_antidiagonal.mp hp
      have hnot : ¬ (j < ij.1 ∧ j < ij.2) := fun h => hout (Finset.mem_filter.mpr ⟨hp, h⟩)
      have h1 : ij.1 ≠ j := by
        intro heq
        have hother : ij.2 = n := by omega
        exact hb' (Prod.ext heq hother)
      have h2 : ij.2 ≠ j := by
        intro heq
        have hother : ij.1 = n := by omega
        exact ha' (Prod.ext hother heq)
      have hlarge : n < ij.1 ∨ n < ij.2 := by omega
      rcases hlarge with hl | hl
      · simp [summand, coeff_eq_zero_of_natDegree_lt (hn.symm ▸ hl)]
      · simp [summand, coeff_eq_zero_of_natDegree_lt (hn.symm ▸ hl)]
  rw [pow_two, coeff_mul]
  change ∑ ij ∈ pairs, summand ij = _
  rw [← Finset.sum_erase_add _ _ ha, ← Finset.sum_erase_add _ _ hb, ← he]
  dsimp only [summand]
  rw [← hn, coeff_natDegree]
  ring

/-- Descending coefficient recovery after selecting one square root of the
leading coefficient of D. The two possible selections give opposite roots. -/
theorem square_root_coeff_recurrence (D U : K[X]) (h : U ^ 2 = D) (hU : U ≠ 0)
    (h₂ : (2 : K) ≠ 0) {j : ℕ} (hj : j < U.natDegree) :
    U.coeff j = (D.coeff (U.natDegree + j) - higherTerms U U.natDegree j) /
      (2 * U.leadingCoeff) := by
  have he := coeff_square_step U U.natDegree j rfl hj
  rw [h] at he
  apply (eq_div_iff (mul_ne_zero h₂ (leadingCoeff_ne_zero.mpr hU))).mpr
  rw [he]
  ring

/-- The initial step reads the degree and the square of the leading
coefficient from the discriminant. -/
theorem square_root_leading (D U : K[X]) (h : U ^ 2 = D) :
    D.natDegree = 2 * U.natDegree ∧ D.leadingCoeff = U.leadingCoeff ^ 2 := by
  rw [← h, natDegree_pow, leadingCoeff_pow]
  exact ⟨rfl, rfl⟩

/-- Selection of the sign of a nonzero leading coefficient determines at
most one square root, in agreement with descending recurrence. -/
theorem square_root_unique_at_leading (U V : K[X]) (h : U ^ 2 = V ^ 2)
    (hU : U ≠ 0) (h₂ : (2 : K) ≠ 0)
    (hLC : U.leadingCoeff = V.leadingCoeff) : U = V := by
  have hp : (U - V) * (U + V) = 0 := by
    calc
      _ = U ^ 2 - V ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hp with he | he
  · exact sub_eq_zero.mp he
  · have hs : U = -V := eq_neg_iff_add_eq_zero.mpr he
    have hc : V.leadingCoeff = -V.leadingCoeff :=
      hLC.symm.trans (by rw [hs, leadingCoeff_neg])
    have hv : V.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
      intro hz
      exact hU (by simpa [hz] using hs))
    have ht : (2 : K) * V.leadingCoeff = 0 := by
      rw [two_mul, ← eq_neg_iff_add_eq_zero]
      exact hc
    exact ((mul_ne_zero h₂ hv) ht).elim

/-- Starting from a supplied leading coefficient, compute one further
coefficient at each step. For a degree-n root call this with n steps.
The input coefficient function belongs to the discriminant. -/
def descendingCoeffs {A : Type*} [AddCommMonoid A] [Mul A] [Sub A] [Div A] [OfNat A 2]
    (disc : ℕ → A) (n : ℕ) (lead : A) : ℕ → ℕ → A
  | 0 => fun i => if i = n then lead else 0
  | t + 1 =>
      let previous := descendingCoeffs disc n lead t
      let j := n - (t + 1)
      let next := (disc (n + j) - sumHigherTerms previous n j) / (2 * lead)
      fun i => if i = j then next else previous i

theorem descendingCoeffs_correct (D U : K[X]) (h : U ^ 2 = D) (hU : U ≠ 0)
    (h₂ : (2 : K) ≠ 0) (t : ℕ) (ht : t ≤ U.natDegree) :
    ∀ i, U.natDegree - t ≤ i →
      descendingCoeffs D.coeff U.natDegree U.leadingCoeff t i = U.coeff i := by
  induction t with
  | zero =>
    intro i hi
    simp only [Nat.sub_zero] at hi
    by_cases he : i = U.natDegree
    · simp [descendingCoeffs, he, coeff_natDegree]
    · simp [descendingCoeffs, he, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hi (Ne.symm he))]
  | succ t ih =>
    let j := U.natDegree - (t + 1)
    have hprev : ∀ i, U.natDegree - t ≤ i →
        descendingCoeffs D.coeff U.natDegree U.leadingCoeff t i = U.coeff i :=
      ih (by omega)
    have hsum : sumHigherTerms
        (descendingCoeffs D.coeff U.natDegree U.leadingCoeff t) U.natDegree j =
        higherTerms U U.natDegree j := by
      unfold higherTerms
      rw [sumHigherTerms_eq_antidiagonal, sumHigherTerms_eq_antidiagonal]
      apply Finset.sum_congr rfl
      intro ij hij
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hij
      rw [hprev ij.1 (by dsimp [j] at h1; omega), hprev ij.2 (by dsimp [j] at h2; omega)]
    intro i hi
    change (if i = j then _ else _) = _
    by_cases he : i = j
    · have hsmall : j < U.natDegree := by dsimp [j]; omega
      rw [if_pos he, he, hsum, ← square_root_coeff_recurrence D U h hU h₂ hsmall]
    · rw [if_neg he, hprev i (by dsimp [j] at he; omega)]

theorem full_descent_correct (D U : K[X]) (h : U ^ 2 = D) (hU : U ≠ 0)
    (h₂ : (2 : K) ≠ 0) :
    descendingCoeffs D.coeff U.natDegree U.leadingCoeff U.natDegree = U.coeff := by
  funext i
  exact descendingCoeffs_correct D U h hU h₂ _ le_rfl i (by simp)

/-- Use the first scalar square root in the supplied field order, then
run the descending recurrence. The caller supplies the degree and the
coefficient function of the discriminant. -/
def recoverSquareCoeffs {A : Type*} [AddCommMonoid A] [Mul A] [Sub A] [Div A]
    [OfNat A 2] [DecidableEq A] (elements : List A) (deg : ℕ) (disc : ℕ → A) : ℕ → A :=
  let n := deg / 2
  let lead := (elements.find? (fun a => decide (a * a = disc deg))).getD 0
  descendingCoeffs disc n lead n

theorem recoverSquareCoeffs_correct [DecidableEq K] (elements : List K)
    (complete : ∀ a : K, a ∈ elements) (D U : K[X]) (h : U ^ 2 = D) (hU : U ≠ 0)
    (h₂ : (2 : K) ≠ 0) :
    recoverSquareCoeffs elements D.natDegree D.coeff = U.coeff ∨
    recoverSquareCoeffs elements D.natDegree D.coeff = (-U).coeff := by
  obtain ⟨hd, hld⟩ := square_root_leading D U h
  have hn : D.natDegree / 2 = U.natDegree := by rw [hd]; omega
  let test := fun a : K => decide (a * a = D.coeff D.natDegree)
  have ht : test U.leadingCoeff = true := by
    simp [test, coeff_natDegree, hld, pow_two]
  cases hfind : elements.find? test with
  | none => exact (List.find?_eq_none.mp hfind _ (complete _) ht).elim
  | some a =>
    have htest := List.find?_some hfind
    have ha : a * a = U.leadingCoeff * U.leadingCoeff := by
      simpa [test, coeff_natDegree, hld, pow_two] using htest
    have hprod : (a - U.leadingCoeff) * (a + U.leadingCoeff) = 0 := by
      calc
        _ = a * a - U.leadingCoeff * U.leadingCoeff := by ring
        _ = 0 := sub_eq_zero.mpr ha
    have hrun : recoverSquareCoeffs elements D.natDegree D.coeff =
        descendingCoeffs D.coeff U.natDegree a U.natDegree := by
      unfold recoverSquareCoeffs
      change descendingCoeffs D.coeff (D.natDegree / 2)
        ((elements.find? test).getD 0) (D.natDegree / 2) = _
      rw [hfind, hn]
      rfl
    rcases mul_eq_zero.mp hprod with hp | hm
    · left
      rw [hrun, sub_eq_zero.mp hp]
      exact full_descent_correct D U h hU h₂
    · right
      rw [hrun, eq_neg_iff_add_eq_zero.mpr hm]
      simpa only [leadingCoeff_neg, natDegree_neg] using
        full_descent_correct D (-U) (by rwa [neg_sq]) (neg_ne_zero.mpr hU) h₂

#print axioms recoverSquareCoeffs
#print axioms recoverSquareCoeffs_correct
#print axioms descendingCoeffs
#print axioms full_descent_correct
#print axioms square_root_leading
#print axioms square_root_unique_at_leading
#print axioms square_root_coeff_recurrence

end DG285.SignedRecovery
