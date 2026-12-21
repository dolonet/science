import SmallField
import FieldWitness
import PaperRoom

namespace Andreev.Network

open DG285.Grid DG29.NW Andreev.Routing

/-- Existence and readout in the parameter range of Theorem 1 for
any given finite field. The size parameter is an upper bound. -/
theorem all_fields {s n m k : ℕ} (hs : 2 ≤ s) (c : Circuit n m) (hm : m ≤ s)
    (K : Type) [Field K] [Fintype K]
    (h : (48504000000 : ℝ) * s * Real.logb 2 (Fintype.card K) ≤
      min (k : ℝ) (Real.sqrt (Fintype.card K))) (hu : k ≤ Fintype.card K / 3) :
    Nonempty (CircuitListWitness K c k) := by
  obtain ⟨p,hchar⟩ := CharP.exists K
  letI : CharP K p := hchar
  obtain ⟨a,hprime,hcard⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨hprime⟩
  have hh : (4 * ((12126000000 : ℕ) : ℝ)) * s * Real.logb 2 (Fintype.card K) ≤
      min (k : ℝ) (Real.sqrt (Fintype.card K)) := by norm_num; exact le_min_iff.mp h
  obtain ⟨L,hl,hlen,hq,hk⟩ := paper_room 12126000000 hs Fintype.one_lt_card hh
  obtain ⟨V,E,v,e,H,size,models⟩ := circuit_graph c
  have bound : 6000000 * (Fintype.card V + Fintype.card E + 1) * L ≤
      12126000000 * (s + 1) * L := Nat.mul_le_mul_right _ (by omega)
  apply witness_of_graph H c models
  by_cases hp : p ≤ 3
  · exact small_graph H K hp hcard hl hlen ((Nat.pow_le_pow_left bound 2).trans hq)
      (bound.trans hk) hu
  · have hp4 : p ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hprime)
    have bound' : 1000000 * (Fintype.card V + Fintype.card E + 1) * L ≤
        12126000000 * (s + 1) * L := Nat.mul_le_mul_right _ (by omega)
    exact field_graph H K (by omega : 5 ≤ p) hl hlen ((Nat.pow_le_pow_left bound' 2).trans hq)
      (bound'.trans hk) hu

#print axioms all_fields

end Andreev.Network
