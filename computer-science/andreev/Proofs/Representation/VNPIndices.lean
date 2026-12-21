import VNP
import FixedSize
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Choose.Factorization

/-! The two index conventions in Corollary 2, starting the Lean index at zero.
Only a polynomial prime bound is needed. A direct binomial argument avoids
assuming an asymptotic estimate for the nth prime. -/
namespace DG29.NW
open scoped BigOperators
open Andreev.Projection

theorem central_bound {n : ℕ} (hn : 0 < n) :
    n.centralBinom ≤ (2*n) ^ Nat.primeCounting' (2*n+1) := by
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  let S := (Finset.range (2*n+1)).filter Nat.Prime
  have he : ∏ p ∈ S, f p = n.centralBinom := by
    rw [← Nat.prod_pow_factorization_centralBinom n]
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro p hp h
    have hu : ¬ p.Prime := fun h' => h (Finset.mem_filter.mpr ⟨hp,h'⟩)
    simp only [f,Nat.factorization_eq_zero_of_non_prime _ hu,pow_zero]
  have hc : Nat.primeCounting' (2*n+1) = S.card := Nat.count_eq_card_filter_range _ _
  rw [hc,← Finset.prod_const,← he]
  exact Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega : 0 < 2*n)

theorem prime_bound (i : ℕ) : Nat.nth Nat.Prime (i+1) ≤ 16*(i+1)^2 := by
  let n := 8*(i+1)^2
  have hn : 4 ≤ n := by dsimp [n]; ring_nf; omega
  by_contra! h
  have hp : 2*n+1 ≤ Nat.nth Nat.Prime (i+1) := by dsimp [n]; omega
  have hc := Nat.monotone_primeCounting' hp
  rw [Nat.primeCounting'_nth_eq] at hc
  have hbase : 2*n ≤ 2^(4+2*(i+1)) := by
    rw [pow_add, Nat.mul_comm 2 (i+1), pow_mul]
    change 2*(8*(i+1)^2) ≤ 16*(2^(i+1))^2
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (le_two_pow_self _) _)
  have he : (4+2*(i+1))*(i+2) ≤ 2*n := by
    dsimp [n]
    ring_nf
    omega
  have hupper : n*n.centralBinom ≤ 4^n := by
    calc
      _ ≤ (2*n)*(2*n)^(i+1) :=
        Nat.mul_le_mul (by omega) ((central_bound (by omega : 0 < n)).trans
          (Nat.pow_le_pow_right (by omega) hc))
      _ = (2*n)^(i+2) := (pow_succ' _ _).symm
      _ ≤ (2^(4+2*(i+1)))^(i+2) := Nat.pow_le_pow_left hbase _
      _ ≤ (2^2)^n := by
        rw [← pow_mul,← pow_mul]
        exact Nat.pow_le_pow_right (by decide) he
      _ = 4^n := rfl
  exact (not_lt.mpr hupper) (Nat.four_pow_lt_mul_centralBinom n hn)

noncomputable abbrev primeAt (i : ℕ) := Nat.nth Nat.Prime (i+1)
instance primeFact (i : ℕ) : Fact (primeAt i).Prime := ⟨Nat.prime_nth_prime _⟩
abbrev primeIndex (i : ℕ) := ZMod (primeAt i)

theorem prime_vnp (R : Type) [Field R] (k : ℕ → ℕ)
    (hk : ∀ i, k i < primeAt i) :
    FormulaVNP R (fun i => primeIndex i × primeIndex i)
      (fun i => nisanWigderson (primeIndex i) R (k i)) := by
  apply family_nw primeIndex R k _ (c := 16) (d := 2)
  · intro i
    rw [ZMod.card]
    exact prime_bound i
  · intro i
    rw [ZMod.card]
    exact hk i

variable (p : ℕ) [hp : Fact p.Prime]
abbrev extIndex (i : ℕ) := GaloisField p (Nat.clog p (i+3))

theorem extIndex_card (i : ℕ) :
    Fintype.card (extIndex p i) = p ^ Nat.clog p (i+3) :=
  GaloisField.card _ _ (Nat.clog_pos hp.out.one_lt (by omega)).ne'

theorem power_bound (i : ℕ) :
    i+3 ≤ Fintype.card (extIndex p i) ∧ Fintype.card (extIndex p i) ≤ (3*p)*(i+1)^1 := by
  rw [extIndex_card, pow_one]
  let m := Nat.clog p (i+3)
  have hm : 0 < m := Nat.clog_pos hp.out.one_lt (by omega)
  refine ⟨Nat.le_pow_clog hp.out.one_lt _,?_⟩
  have h : p^(m-1) < i+3 := Nat.pow_pred_clog_lt_self hp.out.one_lt (by omega)
  calc
    p^m = p*p^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel hm]
    _ ≤ p*(3*(i+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem extension_vnp (R : Type) [Field R] (k : ℕ → ℕ)
    (hk : ∀ i, k i < p ^ Nat.clog p (i+3)) :
    FormulaVNP R (fun i => extIndex p i × extIndex p i)
      (fun i => nisanWigderson (extIndex p i) R (k i)) := by
  exact family_nw (extIndex p) R k
    (fun i => by rw [extIndex_card]; exact hk i) (fun i => (power_bound p i).2)

#print axioms prime_bound
#print axioms prime_vnp
#print axioms extension_vnp
end DG29.NW
