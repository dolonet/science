import Grid.LanguageRectangle
import Grid.GreedyRunVerifier

/-! Restrict the budget verifier and optimizer to the positive
dimension convention of the paper. An empty axis list has product
one. It must still be rejected at this boundary. -/
namespace Grid.Languages
open Complexity.CookTableau BudgetRun
open TimeCircuit (clock)
variable {q a : ℕ} {L : Language}

open BudgetVerify

def positive (bits : List Bool) :=
  match (rectMeter bits).1 with
  | none => false
  | some b => !b.sides.isEmpty

theorem positive_iff (bits : List Bool) :
    positive bits = true ↔ ∃ b, readRect bits = some b ∧ 0 < b.sides.length := by
  rw [positive,rectMeter_value]
  cases readRect bits with
  | none => simp
  | some b =>
    simp only [Option.some.injEq,exists_eq_left']
    cases b.sides <;> simp

def positiveBudget (full : Bool) (bits : List Bool) :=
  ∃ b, readRect bits = some b ∧ 0 < b.sides.length ∧ b.yes full

theorem positive_budget (full : Bool) (bits : List Bool) :
    positiveBudget full bits ↔ positive bits = true ∧ budget false full bits := by
  rw [positive_iff]
  constructor
  · rintro ⟨b,hb,hp,hy⟩
    exact ⟨⟨b,hb,hp⟩,⟨b,hb,hy⟩⟩
  · rintro ⟨⟨b,hb,hp⟩,⟨c,hc,hy⟩⟩
    have hh : b = c := Option.some.inj (hb.symm.trans hc)
    subst c
    exact ⟨b,hb,hp,hy⟩

def positiveVerifier (full : Bool) (bits cert : List Bool) : Bool × ℕ :=
  let v := runRect full bits cert
  (positive bits && v.1,(rectMeter bits).2+1+v.2)

theorem positive_exact (full : Bool) (bits : List Bool) :
    positiveBudget full bits ↔ ∃ cert : List Bool, cert.length ≤ cap bits.length ∧
      (positiveVerifier full bits cert).1 = true := by
  rw [positive_budget]
  change positive bits = true ∧ (∃ b, readRect bits = some b ∧ b.yes full) ↔ _
  rw [runRect_exact]
  simp only [positiveVerifier,Bool.and_eq_true]
  constructor
  · rintro ⟨hp,c,hc,hy⟩
    exact ⟨c,hc,hp,hy⟩
  · rintro ⟨c,hc,hp,hy⟩
    exact ⟨hp,c,hc,hy⟩

theorem extra (A i : ℕ) :
    ∃ K d : ℕ, ∀ bits : List Bool,
      (rectMeter bits).2+1+A*(bits.length+1)^i ≤ K*(bits.length+1)^d := by
  have H := bound_add bound_first (bound_const 1)
  obtain ⟨K,d,h⟩ := bound_add (bound_add (bound_mul (bound_const 56) (bound_pow 2 H))
    (bound_const 1)) (bound_mul (bound_const A) (bound_pow i H))
  exact ⟨K,d,fun bits => (Nat.add_le_add_right
    (Nat.add_le_add_right (rectMeter_cost bits) 1) _).trans (h bits.length 0)⟩

theorem positive_membership :
    ∃ K d : ℕ, ∀ full x, (positiveBudget full x ↔ ∃ cert : List Bool,
      cert.length ≤ cap x.length ∧ (positiveVerifier full x cert).1 = true) ∧
      ∀ cert : List Bool, cert.length ≤ cap x.length →
        cap x.length + (positiveVerifier full x cert).2 ≤ K*(x.length+1)^d := by
  obtain ⟨A,i,h⟩ := budget_membership
  obtain ⟨K,d,hk⟩ := extra A i
  refine ⟨K,d,fun full x => ⟨positive_exact full x,fun cert hc => ?_⟩⟩
  have H := (h false full x).2 cert hc
  change cap x.length + (runRect full x cert).2 ≤ _ at H
  rw [positiveVerifier]
  dsimp only
  rw [Nat.add_left_comm]
  exact (Nat.add_le_add_left H _).trans (hk x)

theorem positive_hard (h : InNP L) :
    ∃ q a, ∃ S : Source q a L, ∃ K d : ℕ, ∀ x : List Bool,
      allowance S x ≤ K*(x.length+1)^d ∧
      (∃ b, readRect (framed S x) = some b ∧ b.sides.length = 1) ∧
      ∀ full, L x ↔ positiveBudget full (framed S x) := by
  obtain ⟨q,a,S,K,d,ha⟩ := framed_hard h
  refine ⟨q,a,S,K,d,fun x => ⟨(ha x).1,(ha x).2.1,fun full => ?_⟩⟩
  obtain ⟨b,hb,hl⟩ := (ha x).2.1
  have hp := (positive_iff _).mpr ⟨b,hb,by omega⟩
  rw [positive_budget,hp,eq_self_iff_true,true_and]
  exact (ha x).2.2 full

end Grid.Languages
