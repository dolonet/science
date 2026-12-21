import MergeFinish
import SortedUnique

namespace Andreev.Direct

def chunk (j b : ℕ) (x : ℕ → ℕ) (i : ℕ) := x (2^j*b + i)

def direction (h j b : ℕ) : Bool := b.testBit (h-j)

/-- Layer j of group h compares opposite positions in each block of length 2^(j+1). -/
def compareLayer (h j : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ :=
  let b := i / 2^(j+1)
  let t := i % 2^(j+1)
  let a := chunk (j+1) b x
  let desc := direction h (j+1) b
  if t < 2^j then earlier desc (2^j) a t else later desc (2^j) a (t-2^j)

def mergeLayers (h : ℕ) : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, x => x
  | j+1, x => mergeLayers h j (compareLayer h j x)

def sortLayers : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, x => x
  | h+1, x => mergeLayers (h+1) (h+1) (sortLayers h x)

theorem chunk_left (j b : ℕ) (x : ℕ → ℕ) :
    chunk j (2*b) x = chunk (j+1) b x := by
  funext i
  simp only [chunk, pow_succ, mul_assoc]

theorem chunk_right (j b : ℕ) (x : ℕ → ℕ) :
    chunk j (2*b+1) x = back (2^j) (chunk (j+1) b x) := by
  funext i
  simp only [chunk,back,pow_succ]
  congr 1
  ring

#print axioms chunk_left
#print axioms chunk_right
#print axioms compareLayer
#print axioms mergeLayers
#print axioms sortLayers

end Andreev.Direct
