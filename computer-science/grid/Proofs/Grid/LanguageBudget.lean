import Grid.LanguageClock

/-! The two minimum-rule problems. Membership is on arbitrary bit
strings. The single reducer for a source language works for either
rule convention. -/
namespace Grid.Languages
open Complexity.CookTableau BudgetRun
open TimeCircuit (clock)
variable {q a : ℕ} {L : Language}

open BudgetVerify

def budget (row full : Bool) (x : List Bool) :=
  ∃ b, (if row then readRow x else readRect x) = some b ∧ b.yes full

def verifier (row full : Bool) : List Bool → List Bool → Bool × ℕ :=
  if row then runRow full else runRect full

theorem budget_membership :
    ∃ K d : ℕ, ∀ row full x,
      (budget row full x ↔ ∃ cert : List Bool, cert.length ≤ cap x.length ∧
        (verifier row full x cert).1 = true) ∧
      ∀ cert : List Bool, cert.length ≤ cap x.length →
        cap x.length + (verifier row full x cert).2 ≤ K*(x.length+1)^d := by
  have hc := bound_cert_cap bound_first
  obtain ⟨K,d,h⟩ := bound_add hc (bound_verifier bound_first hc)
  refine ⟨K,d,fun row full x => ⟨?_,fun cert he => ?_⟩⟩
  · cases row
    · exact runRect_exact full x
    · exact runRow_exact full x
  · have hm : (verifier row full x cert).2 ≤ totalCharge x.length cert.length := by
      cases row
      · exact runRect_time full x cert
      · exact runRow_time full x cert
    exact (Nat.add_le_add_left (hm.trans (verifier_charge_mono le_rfl he)) _).trans (h x.length 0)

def smallRow (S : Source q a L) (x : List Bool) :=
  compileBudgetRows S.machine S.zero S.one x (S.time x)

theorem budget_correct (S : Source q a L) (x : List Bool) (full : Bool) :
    L x ↔ budget true full (smallRow S x).value :=
  (S.accepts x).trans ((compileBudgetRows_verified _ _ _ _ _ full).trans
    (runRow_exact full _).symm)

theorem budget_polynomial (S : Source q a L) :
    ∃ K d : ℕ, ∀ x : List Bool,
      (smallRow S x).visits + (smallRow S x).value.length ≤ K*(x.length+1)^d := by
  let r := S.machine.instructions.length
  obtain ⟨A,i,h⟩ := bound_add (sourceMatchingCap_polynomial q a r)
    (compiledBitCharge_polynomial q a r)
  obtain ⟨K,d,hk⟩ := substitute S A i
  exact ⟨K,d,fun x => (Nat.add_le_add (compileBudgetRows_cost _ _ _ _ _)
    (compileBudgetRows_output_length _ _ _ _ _)).trans
      ((h x.length (S.time x)).trans (hk x))⟩

theorem budget_hard (h : InNP L) :
    ∃ q a, ∃ S : Source q a L, ∃ K d : ℕ, ∀ x : List Bool,
      (smallRow S x).visits + (smallRow S x).value.length ≤ K*(x.length+1)^d ∧
      ∀ full, L x ↔ budget true full (smallRow S x).value := by
  obtain ⟨q,a,⟨S⟩⟩ := h
  obtain ⟨K,d,hk⟩ := budget_polynomial S
  exact ⟨q,a,S,K,d,fun x => ⟨hk x,budget_correct S x⟩⟩

end Grid.Languages
