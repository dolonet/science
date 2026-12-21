import SumOverNum
import MeetSpec

namespace Andreev.Bit

variable {V : Type} [DecidableEq V]

def meetTick (e : Numbering V) (R : V → Finset V) (p : V × V) : ℕ :=
  (e.prod e).size * (R p.1 ∩ R p.2).card + ((e.prod e).rank p).val

def meetTicks (e : Numbering V) : ℕ := (e.prod e).size * (e.size + 1)

def freeMeet (R : V → Finset V) (S : Finset V) (k : V × V → ℕ)
    (m : V × V → V) (p : V × V) (t : V) : Prop :=
  t ∈ R p.1 ∩ R p.2 ∧
  (S.filter fun z => k (p.1,z) < k p ∧ m (p.1,z) = t).card < 16 ∧
  (S.filter fun z => k (z,p.2) < k p ∧ m (z,p.2) = t).card < 16

#print axioms meetTick
#print axioms meetTicks
#print axioms freeMeet

end Andreev.Bit
