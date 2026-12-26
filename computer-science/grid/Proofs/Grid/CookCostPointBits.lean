import Grid.CookCostRadix

/-! A bit implementation of the actual incidence-point predicate in the
matching table meter. Both the block partition and the label bit are
computed from the vertex word. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau (Scan)

theorem divideCore_quotient_length (divisor xs : List Bool) :
    (divideCore divisor xs).value.quotient.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [divideCore,List.length_cons]
    split <;> simp [ih]

theorem divide_quotient_length (xs divisor : List Bool) :
    (divide xs divisor).value.quotient.length ≤ xs.length := by
  unfold divide
  dsimp only
  split
  · rw [divideCore_quotient_length]
  · simp

def blockPointBits (side vertex block coordinate : List Bool) (wanted : Bool) : Scan Bool :=
  let partition := divide vertex side
  let inBlock := equal partition.value.quotient block
  let bit := getBit vertex coordinate
  ⟨inBlock.value && (bit.value == wanted),partition.visits+inBlock.visits+bit.visits+3⟩

theorem blockPointBits_value (side vertex block coordinate : List Bool) (wanted : Bool) :
    (blockPointBits side vertex block coordinate wanted).value = decide
      (value vertex/value side = value block ∧ (value vertex).testBit (value coordinate) = wanted) := by
  unfold blockPointBits
  dsimp only
  rw [equal_value,getBit_value,(divide_value vertex side).1]
  apply Bool.eq_iff_iff.mpr
  simp

theorem blockPointBits_index {a : ℕ} (v : Fin (3*a)) (j : Tripartite.Slots (3*a)) :
    (blockPointBits a.bits v.val.bits j.1.val.bits j.2.1.val.bits j.2.2).value =
      Tripartite.blockPoint ThreeMatching.blockPart v j := by
  simp only [blockPointBits_value,value_bits,Tripartite.blockPoint,Tripartite.label,
    ThreeMatching.blockPart,finProdFinEquiv_symm_apply,Fin.divNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Fin.ext_iff]

theorem blockPointBits_visits (side vertex block coordinate : List Bool) (wanted : Bool)
    {w : ℕ} (hs : side.length ≤ w) (hv : vertex.length ≤ w)
    (hb : block.length ≤ w) (hc : coordinate.length ≤ w) :
    (blockPointBits side vertex block coordinate wanted).visits ≤ 3*wordPrice w+3 := by
  have hp := (primitives_bounded vertex side hv hs).2.2.2.1
  have hq := (divide_quotient_length vertex side).trans hv
  have he := (primitives_bounded (divide vertex side).value.quotient block hq hb).2.2.2.2.2
  have hk := (primitives_bounded vertex coordinate hv hc).2.2.2.2.1
  unfold blockPointBits
  dsimp only
  omega

end Grid.Pipeline.Binary
