import FieldVerifier
import TrialTime
import GuardTime
import WordFirst
import FieldOrders

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A]
  {x : I → List A} {s p a : I → ℕ}

/-- The binary floor logarithm is the first index whose next power exceeds the input. -/
theorem WordTime.logTwo (size : WordTime x (fun t => marks (s t)))
    (hs : ∀ t, 2 ≤ s t) :
    WordTime x (fun t => marks (Nat.log 2 (s t))) := by
  let trial (t : I) (j : Fin (s t)) :=
    decide (s t < min (s t + 1) (2 ^ (j.val + 1)))
  let env := fun k : (t : I) × Fin (s t) => x k.1
  let pos := fun k : (t : I) × Fin (s t) => marks k.2.val
  let input := fun k => wordPair (env k) (pos k)
  have sizeAt := (WordTime.fst env pos).trans (size.reindex Sigma.fst)
  have exponent := (WordTime.snd env pos).add (WordTime.fixed input (marks 1))
  have power := (WordTime.fixed input (marks 2)).cappedPow exponent sizeAt
  have hnz (t : I) : s t ≠ 0 := by
    have := hs t
    omega
  let answer (t : I) : Fin (s t) :=
    ⟨Nat.log 2 (s t), Nat.log_lt_of_lt_pow (hnz t) (Nat.lt_two_pow (s t))⟩
  refine WordTime.firstFin trial size (sizeAt.lt power) answer (fun t => firstFin_iff.mpr ?_)
  constructor
  · exact decide_eq_true (lt_min (Nat.lt_succ_self _)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s t)))
  · intro j hj
    have leLog : j.val + 1 ≤ Nat.log 2 (s t) := Nat.succ_le_of_lt hj
    have leSize := Nat.pow_le_of_le_log (hnz t) leLog
    exact decide_eq_false (not_lt_of_ge ((min_le_right _ _).trans leSize))

/-- The ceiling logarithm is the first exponent whose power reaches the input. -/
theorem WordTime.clogBase (base : WordTime x (fun t => marks (p t)))
    (value : WordTime x (fun t => marks (a t)))
    (hp : ∀ t, 2 ≤ p t) (ha : ∀ t, 2 ≤ a t) :
    WordTime x (fun t => marks (Nat.clog (p t) (a t))) := by
  let trial (t : I) (j : Fin (a t)) :=
    decide (a t ≤ min (a t + 1) (p t ^ j.val))
  let env := fun k : (t : I) × Fin (a t) => x k.1
  let pos := fun k : (t : I) × Fin (a t) => marks k.2.val
  have valueAt := (WordTime.fst env pos).trans (value.reindex Sigma.fst)
  have baseAt := (WordTime.fst env pos).trans (base.reindex Sigma.fst)
  have power := baseAt.cappedPow (WordTime.snd env pos) valueAt
  have hp' (t : I) : 1 < p t := hp t
  have bound (t : I) : Nat.clog (p t) (a t) < a t := by
    have enough := Nat.lt_two_pow (a t - 1)
    have h := ha t
    have leTwo : a t ≤ 2 ^ (a t - 1) := by omega
    have leBase := leTwo.trans (pow_le_pow_left' (hp t) (a t - 1))
    have clogLe := (Nat.le_pow_iff_clog_le (hp' t)).mp leBase
    omega
  let answer (t : I) : Fin (a t) := ⟨Nat.clog (p t) (a t), bound t⟩
  refine WordTime.firstFin trial value (valueAt.le power) answer
    (fun t => firstFin_iff.mpr ?_)
  constructor
  · exact decide_eq_true (le_min (Nat.le_succ _) (Nat.le_pow_clog (hp' t) (a t)))
  · intro j hj
    have hlt := (Nat.pow_lt_iff_lt_clog (hp' t)).mpr
      (show j.val < Nat.clog (p t) (a t) from hj)
    exact decide_eq_false (not_le_of_gt (lt_of_le_of_lt (min_le_right _ _) hlt))

/-- The target uses only fixed-degree products of unary words. -/
theorem WordTime.target (B : ℕ) (size : WordTime x (fun t => marks (s t)))
    (hs : ∀ t, 2 ≤ s t) :
    WordTime x (fun t => marks (Andreev.Network.target B (s t))) := by
  have logSucc := (size.logTwo hs).add (WordTime.fixed x (marks 1))
  have square := size.mul size
  have cube := (logSucc.mul logSucc).mul logSucc
  have run := ((WordTime.fixed x (marks (B + 2 ^ 128))).mul square).mul cube
  have pow_three (z : ℕ) : z ^ 3 = z * z * z := by rw [pow_succ, pow_two]
  simpa only [Andreev.Network.target, pow_two, pow_three] using run

theorem powerOrder_bounds {p a : ℕ} (hp : 2 ≤ p) (ha : 2 ≤ a) :
    0 < Nat.clog p a ∧ a ≤ p ^ Nat.clog p a ∧ p ^ Nat.clog p a ≤ p * a := by
  have hp' : 1 < p := hp
  have hpos := Nat.clog_pos hp' ha
  refine ⟨hpos, Nat.le_pow_clog hp' a, ?_⟩
  calc
    p ^ Nat.clog p a = p * p ^ (Nat.clog p a).pred := by
      rw [← pow_succ', show (Nat.clog p a).pred + 1 = Nat.clog p a from
        Nat.succ_pred_eq_of_pos hpos]
    _ ≤ p * a := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self hp' ha).le

/-- The least power at least the input is bounded by the product of base and input. -/
theorem WordTime.powerOrder (base : WordTime x (fun t => marks (p t)))
    (value : WordTime x (fun t => marks (a t)))
    (hp : ∀ t, 2 ≤ p t) (ha : ∀ t, 2 ≤ a t) :
    WordTime x (fun t => marks (p t ^ Nat.clog (p t) (a t))) := by
  refine (base.cappedPow (base.clogBase value hp ha) (base.mul value)).congr (fun _ => rfl) ?_
  intro t
  rw [min_eq_right ((powerOrder_bounds (hp t) (ha t)).2.2.trans (Nat.le_succ _))]

#print axioms WordTime.logTwo
#print axioms WordTime.clogBase
#print axioms WordTime.target
#print axioms powerOrder_bounds
#print axioms WordTime.powerOrder

end Andreev.Bit
