import Grid.CookBitSignedRunWidth

/-! The header count and its canonical address width are computed by the
same binary registers that supply the record loops. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau

structure SignedHeader where
  vars : List Bool
  terms : List Bool
  cells : List Bool
  width : ℕ

def prepareSignedHeader (m k : ℕ) : Scan SignedHeader :=
  let v := signedCountTo m
  let c := signedCountTo k
  let sum := add false v.value c.value
  let cells := add false sum.value [true,true]
  let next := add true cells.value []
  let tight := tightSignedWord next.value
  ⟨⟨v.value,c.value,cells.value,tight.value.length+6⟩,
    v.visits+c.visits+sum.visits+cells.visits+next.visits+tight.visits+tight.value.length+7⟩

@[simp] theorem prepareSignedHeader_vars (m k : ℕ) :
    value (prepareSignedHeader m k).value.vars = m := signedCountTo_value m

@[simp] theorem prepareSignedHeader_terms (m k : ℕ) :
    value (prepareSignedHeader m k).value.terms = k := signedCountTo_value k

@[simp] theorem prepareSignedHeader_cells (m k : ℕ) :
    value (prepareSignedHeader m k).value.cells = m+k+3 := by
  simp [prepareSignedHeader,add_value,value_cons]

@[simp] theorem prepareSignedHeader_width (m k : ℕ) :
    (prepareSignedHeader m k).value.width = (m+k+4).size+6 := by
  simp only [prepareSignedHeader,tightSignedWord_length,add_value,signedCountTo_value,value_nil,
    Bool.toNat_true,Bool.toNat_false,Nat.add_zero,value_cons]

def signedHeaderCharge (U : ℕ) : ℕ := 2*(U*(10*U+4)+1)+60*U+50

theorem prepareSignedHeader_cost (m k U : ℕ) (h : m+k+8 ≤ U) :
    (prepareSignedHeader m k).visits ≤ signedHeaderCharge U := by
  let M := signedCountTo m
  let K := signedCountTo k
  let S := add false M.value K.value
  let C := add false S.value [true,true]
  let L := add true C.value []
  let W := tightSignedWord L.value
  have hm := signedCountTo_length m
  have hk := signedCountTo_length k
  have hs := add_length false M.value K.value
  have hc := add_length false S.value [true,true]
  have hl := add_length true C.value []
  have hw : W.value.length ≤ L.value.length := by
    exact (tightSignedWord_length L.value).le.trans (Nat.size_le.mpr (value_lt_pow L.value))
  change M.value.length ≤ m at hm
  change K.value.length ≤ k at hk
  change S.value.length ≤ max M.value.length K.value.length+1 at hs
  change C.value.length ≤ max S.value.length 2+1 at hc
  simp only [List.length_nil,Nat.max_zero] at hl
  change L.value.length ≤ C.value.length+1 at hl
  have hs' : S.value.length ≤ m+k+1 := hs.trans (Nat.add_le_add_right
    (max_le (by omega) (by omega)) 1)
  have hc' : C.value.length ≤ m+k+3 := hc.trans (Nat.add_le_add_right
    (max_le (by omega) (by omega)) 1)
  have hv := add_visits false M.value K.value
  have he := add_visits false S.value [true,true]
  have hf := add_visits true C.value []
  change C.visits ≤ 10*(S.value.length+2)+2 at he
  change L.visits ≤ 10*(C.value.length+0)+2 at hf
  have ht := tightSignedWord_cost L.value
  change W.visits = 4*L.value.length+1 at ht
  have hm' := (signedCountTo_cost m).trans
    (Nat.add_le_add_right (Nat.mul_le_mul (by omega : m ≤ U) (by omega : 10*m+4 ≤ 10*U+4)) 1)
  have hk' := (signedCountTo_cost k).trans
    (Nat.add_le_add_right (Nat.mul_le_mul (by omega : k ≤ U) (by omega : 10*k+4 ≤ 10*U+4)) 1)
  change M.visits+K.visits+S.visits+C.visits+L.visits+W.visits+W.value.length+7 ≤ signedHeaderCharge U
  change M.visits ≤ _ at hm'
  change K.visits ≤ _ at hk'
  change S.visits ≤ _ at hv
  unfold signedHeaderCharge
  omega

end Grid.Pipeline.Binary
