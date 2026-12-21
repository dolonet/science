import PackedProduct
import PackedRank
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset

namespace Andreev.SixCheck

open scoped BigOperators

/-- A bit of a packed row interpreted as a field element. -/
def wt (r i : ℕ) : ZMod 2 := if r.testBit i then 1 else 0

/-- Evaluate check i using the first n rows as coefficient columns. -/
def E {n t : ℕ} (M : ℕ) (x : Fin n → ZMod 2) (i : ℕ) : ZMod 2 :=
  ∑ j : Fin n, x j * wt (packedRow (n + t) M j.val) i

/-- Row properties preserved by adding any coefficient row survive elimination. -/
def PackedRowInvariant (w n d M R : ℕ) : Prop :=
  ∀ P : ℕ → ℕ → Prop,
    (∀ i, i < n + d → P i (packedRow w M i)) →
    (∀ i j r s, i < n + d → j < n → P i r → P j s → P i (r ^^^ s)) →
    ∀ i, i < n + d → P i (packedRow w R i)

private theorem wt_xor (r s i : ℕ) : wt (r ^^^ s) i = wt r i + wt s i := by
  unfold wt
  rw [Nat.testBit_xor]
  cases r.testBit i <;> cases s.testBit i <;> decide

private theorem wt_mul_pow_two (r n i : ℕ) :
    wt (r * 2 ^ n) i = if n ≤ i then wt r (i - n) else 0 := by
  rw [← Nat.shiftLeft_eq]
  by_cases hi : n ≤ i <;> simp [wt, hi]

/-- Every reduced row is a combination of the input columns, with its own
input right-hand side added for rows beyond the coefficient columns. -/
theorem packedRow_span {n t d M R : ℕ}
    (h : PackedRowInvariant (n + t) n d M R) (i : ℕ) (hi : i < n + d) :
    ∃ x : Fin n → ZMod 2, ∀ k : Fin (n + t),
      wt (packedRow (n + t) R i) k.val =
        E (t := t) M x k.val + if i < n then 0 else wt (packedRow (n + t) M i) k.val := by
  refine h (fun j r => ∃ x : Fin n → ZMod 2, ∀ k : Fin (n + t),
    wt r k.val = E (t := t) M x k.val +
      if j < n then 0 else wt (packedRow (n + t) M j) k.val) ?_ ?_ i hi
  · intro j _
    by_cases hj : j < n
    · let a : Fin n := ⟨j, hj⟩
      refine ⟨fun b => if b = a then 1 else 0, fun k => ?_⟩
      simp only [E, hj, if_true, add_zero]
      rw [Finset.sum_eq_single a]
      · simp [a]
      · intro b _ hba
        simp [hba]
      · simp
    · exact ⟨fun _ => 0, fun k => by simp [E, hj]⟩
  · intro a b r s _ hb hr hs
    obtain ⟨x, hx⟩ := hr
    obtain ⟨y, hy⟩ := hs
    refine ⟨fun j => x j + y j, fun k => ?_⟩
    rw [wt_xor, hx k, hy k, if_pos hb, add_zero]
    simp only [E, add_mul, Finset.sum_add_distrib]
    ac_rfl

/-- An identity coefficient block after elimination gives bijective evaluation
on the first n checks. -/
theorem packedBasis_bijective {n t d M R : ℕ}
    (h : PackedRowInvariant (n + t) n d M R)
    (hid : ∀ i : Fin n, packedRow (n + t) R i.val % 2 ^ n = 2 ^ i.val) :
    Function.Bijective (fun x : Fin n → ZMod 2 => fun i : Fin n => E (t := t) M x i.val) := by
  classical
  have unit : ∀ a : Fin n, ∃ x : Fin n → ZMod 2, ∀ i : Fin n,
      E (t := t) M x i.val = if a = i then 1 else 0 := by
    intro a
    obtain ⟨x, hx⟩ := packedRow_span h a.val (by omega)
    refine ⟨x, fun i => ?_⟩
    have hw := hx ⟨i.val, by omega⟩
    simp only [a.isLt, if_true, add_zero] at hw
    rw [← hw]
    unfold wt
    have hbit := congrArg (fun r : ℕ => r.testBit i.val) (hid a)
    simp only [Nat.testBit_mod_two_pow, i.isLt, decide_True, Bool.true_and] at hbit
    rw [hbit]
    by_cases hai : a = i
    · subst i
      simp
    · have hne : a.val ≠ i.val := mt Fin.val_inj.mp hai
      simp [Nat.testBit_two_pow_of_ne hne, hai]
  choose v hv using unit
  have surj : Function.Surjective
      (fun x : Fin n → ZMod 2 => fun i : Fin n => E (t := t) M x i.val) := by
    intro y
    refine ⟨fun j => ∑ a : Fin n, y a * v a j, funext fun i => ?_⟩
    change E (t := t) M (fun j => ∑ a : Fin n, y a * v a j) i.val = y i
    calc
      _ = ∑ a : Fin n, y a * E (t := t) M (v a) i.val := by
        simp only [E, Finset.sum_mul, mul_assoc, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = y i := by simp [hv, mul_ite]
  exact ⟨Finite.injective_iff_surjective.mpr surj, surj⟩

/-- A reduced right-hand side with a zero coefficient block stores the
remaining checks of the unique solution. -/
theorem packedResponse_eq {n t d M R : ℕ} {response : Fin d → ℕ}
    (h : PackedRowInvariant (n + t) n d M R)
    (hid : ∀ i : Fin n, packedRow (n + t) R i.val % 2 ^ n = 2 ^ i.val)
    (hout : ∀ j : Fin d, packedRow (n + t) R (n + j.val) = response j * 2 ^ n)
    (hin : ∀ j : Fin d, packedRow (n + t) M (n + j.val) < 2 ^ n)
    (j : Fin d) (x : Fin n → ZMod 2)
    (hx : ∀ i : Fin n, E (t := t) M x i.val = wt (packedRow (n + t) M (n + j.val)) i.val)
    (l : Fin t) :
    E (t := t) M x (n + l.val) = wt (response j) l.val := by
  obtain ⟨v, hv⟩ := packedRow_span h (n + j.val) (by omega)
  have heq : ∀ k : Fin (n + t),
      (if n ≤ k.val then wt (response j) (k.val - n) else 0) =
        E (t := t) M v k.val + wt (packedRow (n + t) M (n + j.val)) k.val := by
    intro k
    simpa only [hout j, wt_mul_pow_two, if_neg (Nat.not_lt.mpr (Nat.le_add_right n j.val))]
      using hv k
  have hvx : v = x := by
    apply (packedBasis_bijective h hid).1
    funext i
    change E (t := t) M v i.val = E (t := t) M x i.val
    rw [hx i]
    have hlo := heq ⟨i.val, by omega⟩
    simp only [Fin.val_mk, if_neg (Nat.not_le.mpr i.isLt)] at hlo
    rw [eq_neg_of_add_eq_zero_left hlo.symm, ZMod.neg_eq_self_mod_two]
  subst v
  have hup := heq ⟨n + l.val, by omega⟩
  have hz : wt (packedRow (n + t) M (n + j.val)) (n + l.val) = 0 := by
    have hlt : packedRow (n + t) M (n + j.val) < 2 ^ (n + l.val) :=
      (hin j).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right n l.val))
    simp [wt, Nat.testBit_lt_two_pow hlt]
  simpa only [Fin.val_mk, Nat.le_add_right, if_true, Nat.add_sub_cancel_left, hz, add_zero]
    using hup.symm

#print axioms Andreev.SixCheck.packedRow_span
#print axioms Andreev.SixCheck.packedBasis_bijective
#print axioms Andreev.SixCheck.packedResponse_eq

end Andreev.SixCheck
