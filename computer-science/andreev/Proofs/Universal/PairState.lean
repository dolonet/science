import PairSupply
import ConjugatePoolTime
import ReflectionList
import TableFold

namespace Andreev.Two

open Andreev.Bit

variable {F K V : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]
  [DecidableEq K] [Fintype V] (q : SquareField F K) (r : V → Reflection F) (e : Numbering V)
  (k : Numbering K)

def SquareField.available (j : Fin e.size) (t : V → K) (z : K) : Prop :=
  z ∈ q.pool (r (e.elem j)) ∧ ∀ a : V, (e.rank a).val < j.val →
    z ≠ t a ∧ z ≠ q.σ (t a)

noncomputable def SquareField.nextPoint (room : 2 * Fintype.card V + 2 ≤ Fintype.card F) (j : Fin e.size) (t : V → K) : K :=
  k.first (q.available r e j t) (q.supply r e room j t)

noncomputable def SquareField.pairState : (2 * Fintype.card V + 2 ≤ Fintype.card F) →
    ℕ → V → K
  | _, 0 => fun _ => 0
  | h, l + 1 => fun a =>
    let t := SquareField.pairState h l
    if hj : l < e.size then
      if (e.rank a).val = l then q.nextPoint r e k h ⟨l,hj⟩ t else t a
    else t a

#print axioms SquareField.pairState

end Andreev.Two
