import Grid.LanguageClock

/-! Negative bounded acceptance is the yes-instance of recognition.
The printed output is independent of the selected target and of
all sign caps above the minimal pair (2,2). -/
namespace Grid.Languages
open Complexity.CookTableau BudgetRun
open TimeCircuit (clock)
variable {q a : ℕ} {L : Language}

open DirectoryReduction Physical.Direct Pipeline.Binary
open RowBridge (bookBits)

def send (S : Source q a L) (x : List Bool) :=
  bookBits (signed S.machine S.zero S.one x (S.time x))

def visits (S : Source q a L) (x out : List Bool) :=
  let v := runSignedPackedSource S.machine S.zero S.one x (S.time x)
  v.visits + reframe v.value out

theorem conp_hard (h : InCoNP L) :
    ∃ q a, ∃ S : Source q a (fun x => ¬L x), ∃ K d : ℕ, ∀ x : List Bool,
      ∃ out, send S x = some out ∧ visits S x out ≤ K*(x.length+1)^d ∧
        ∀ i j, Row out (i+2) (j+2) 3 (L x) := by
  obtain ⟨q,a,⟨S⟩⟩ := h
  obtain ⟨A,i,ha⟩ := signed_directory S.machine S.zero S.one
  obtain ⟨K,d,hk⟩ := substitute S A i
  refine ⟨q,a,S,K,d,fun x => ?_⟩
  obtain ⟨⟨out,he,ht⟩,hr⟩ := ha x (S.time x)
  have hy : (¬∃ t ≤ S.time x, S.machine.toMachine.acceptsAt (inputSymbols S.zero S.one x) t)
      = L x := propext ((not_congr (S.accepts x).symm).trans not_not)
  have hh := row hr he
  rw [hy] at hh
  exact ⟨out,he,ht.trans (hk x),fun i j => widen hh (by omega) (by omega) le_rfl rfl⟩

end Grid.Languages
