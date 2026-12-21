import PowerTest

namespace Andreev.Trace

open Polynomial Finset
open scoped BigOperators

variable {K : Type} [Field K]

noncomputable def tr (p h : ℕ) (x : K) : K :=
  ∑ j in range h, x ^ (p^j)

noncomputable def delta (p : ℕ) (C G : K[X]) : K[X] :=
  G^p - C^(p-1)*G

def Pass (p h : ℕ) (C N : K[X]) : Prop :=
  ∀ x : K, C.eval x ≠ 0 → tr p h (N.eval x / C.eval x ^ p) = 0

noncomputable def block (p t : ℕ) (C R : K[X]) : K[X] :=
  ∑ j in range t, C^(p^t+1-p*p^j) * R^(p^j)

end Andreev.Trace
