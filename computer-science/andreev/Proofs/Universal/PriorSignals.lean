import SiteRule
import SignalOrder
import NetRules

namespace Andreev.Bit

variable {d : ℕ}

def priorS (k : ℕ) (S : Lane d → Bool) (a : Lane d) : Bool :=
  if sourceKey d a.h a.j < k then S a else false

def priorR (k : ℕ) (R : Lane d → Bool) (a : Lane d) : Bool :=
  if returnKey d a.h a.j < k then R a else false

noncomputable def priorRecord (k : ℕ) (S R : Lane d → Bool) : Records d :=
  packSignals (priorS k S) (priorR k R)

theorem prior_read (k : ℕ) (S R : Lane d → Bool) :
    readSignal (priorRecord k S R) false = priorS k S ∧
    readSignal (priorRecord k S R) true = priorR k R :=
  packSignals_read _ _

#print axioms prior_read

end Andreev.Bit
