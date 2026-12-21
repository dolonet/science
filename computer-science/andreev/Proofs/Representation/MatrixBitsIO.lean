import UnaryPrefix

namespace Andreev.Bit

def RawMatrix.serialize (r : RawMatrix) : List Bool :=
  putPrefix r.p (putPrefix r.d (r.lower ++ r.cells))

def parseMatrix (x : List Bool) : RawMatrix :=
  let p := readPrefix x
  let d := readPrefix (skipPrefix x)
  let rest := skipPrefix (skipPrefix x)
  ⟨p,d,rest.take (d*p),rest.drop (d*p)⟩

theorem RawMatrix.parse_serialize {r : RawMatrix} (h : r.shaped) :
    parseMatrix r.serialize = r := by
  obtain ⟨a,ha⟩ := validArray_iff.mp h.2.1
  have len : r.lower.length = r.d * r.p := ha ▸ numericTable_length a
  simp only [parseMatrix,serialize,readPrefix_put,skipPrefix_put,← len,
    List.take_left,List.drop_left]

theorem RawMatrix.cells_le (r : RawMatrix) : r.cells.length ≤ r.serialize.length := by
  simp [serialize,putPrefix]
  omega

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {y : I → List Bool} {r : I → RawMatrix}

theorem WordTime.parseMatrix (bits : WordTime x y) :
    MatrixCost x (fun i => Andreev.Bit.parseMatrix (y i)) := by
  have p := bits.readPrefix
  have d := bits.skipPrefix.readPrefix
  have payload := bits.skipPrefix.skipPrefix
  exact ⟨p,d,payload.take (d.mul p),payload.drop (d.mul p)⟩

theorem MatrixCost.serialize (data : MatrixCost x r) :
    WordTime x (fun i => (r i).serialize) :=
  data.base.putPrefix (data.degree.putPrefix (data.lower.append data.cells))

#print axioms RawMatrix.serialize
#print axioms parseMatrix
#print axioms RawMatrix.parse_serialize
#print axioms RawMatrix.cells_le
#print axioms WordTime.parseMatrix
#print axioms MatrixCost.serialize

end Andreev.Bit
