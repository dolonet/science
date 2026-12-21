import ClockPairs
import PairAddresses
import PairOutputs

namespace Andreev.Direct

variable {d : ℕ}

theorem clock_sites (hd : 0 < d) (t : ℕ) (i : Position d) :
    let u := lowSite hd t i
    let v := highSite hd t i
    u ≠ v ∧ (i = u ∨ i = v) ∧ lowSite hd t u = u ∧ highSite hd t u = v ∧
      lowSite hd t v = u ∧ highSite hd t v = v := by
  simpa only [lowSite,highSite,ne_eq,Fin.ext_iff] using
    pair_addresses (groupAt d t) (levelAt d t) i.val

theorem clock_outputs (hd : 0 < d) (t : ℕ) (i : Position d) (x : ℕ → ℕ)
    (active : levelAt d t < groupAt d t) :
    let u := lowSite hd t i
    let v := highSite hd t i
    clockStep d t x u.val = min (x u.val) (x v.val) ∧
      clockStep d t x v.val = max (x u.val) (x v.val) := by
  rw [clockStep,if_pos active]
  exact pair_outputs _ _ _ _

#print axioms clock_sites
#print axioms clock_outputs

end Andreev.Direct
