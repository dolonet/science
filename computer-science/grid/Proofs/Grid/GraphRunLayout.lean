import Grid.GraphRunArithmetic

/-! The mixed radices and output header are computed in fixed registers.
The indexing parameters on the registers are erased before execution. -/
namespace Grid.LogGraph.Run
open Tape
variable {states alphabet : ℕ}

abbrev Exact (w value : ℕ) := {u : Word w // u.val = value}

def exactWord {w n : ℕ} (h : n < 2^w) : Exact w n := ⟨⟨n,h⟩,rfl⟩

def exactAdd {w a b : ℕ} (x : Exact w a) (y : Exact w b) (h : a+b < 2^w) :
    Exact w (a+b) :=
  ⟨add x.val y.val (by simpa only [x.property,y.property] using h),
    by rw [add_value,x.property,y.property]⟩

def exactMul {w a b : ℕ} (x : Exact w a) (y : Exact w b) (h : a*b < 2^w) :
    Exact w (a*b) :=
  ⟨mul x.val y.val (by simpa only [x.property,y.property] using h),
    by rw [mul_value,x.property,y.property]⟩

def exactOne {w : ℕ} (h : 0 < w) : Exact w 1 := ⟨one h,rfl⟩

def exactPower {w b : ℕ} (x : Exact w b) (h : 0 < w) (j : ℕ) (hj : b^j < 2^w) (hc : j < 2^w) :
    Exact w (b^j) :=
  ⟨power x.val j (one h) (by change 1 * x.val.val ^ j < 2^w; rwa [one_mul,x.property]) hc,
    by rw [power_value]; change 1 * x.val.val ^ j = b^j; rw [one_mul,x.property]⟩

theorem width_pos (M : Machine states alphabet) (n : ℕ) : 0 < wordBits M n := by
  unfold wordBits
  omega

theorem cells_fit (M : Machine states alphabet) (n : ℕ) :
    vertexCount M n+3 < 2^wordBits M n := by
  let x := List.replicate n false
  simpa only [List.length_replicate,x] using header_fits M x

theorem vertex_fit (M : Machine states alphabet) (n : ℕ) :
    vertexCount M n < 2^wordBits M n :=
  (Nat.le_add_right ..).trans_lt (cells_fit M n)

theorem scalar_fit (M : Machine states alphabet) (n : ℕ) :
    ∀ z ∈ [n,n+1,n+2,states,alphabet,M.factor,logWidth n,workSize M n,
      alphabet^workSize M n,vertexCount M n,vertexCount M n+1,vertexCount M n+2,
      vertexCount M n+3,wordBits M n], z < 2^wordBits M n := by
  let x := List.replicate n false
  have h := scalar_words M x
  simp only [x,List.length_replicate] at h
  exact fun z hz => Nat.size_le.mp (h z hz)

theorem radix_fit (M : Machine states alphabet) (n : ℕ) :
    workSize M n*alphabet^workSize M n < 2^wordBits M n ∧
    (n+2)*(workSize M n*alphabet^workSize M n) < 2^wordBits M n ∧
    configCount M n < 2^wordBits M n := by
  let x := List.replicate n false
  have h := radix_words M x
  have he : x.length = n := List.length_replicate ..
  simp only [he] at h
  exact ⟨Nat.size_le.mp h.1,Nat.size_le.mp h.2.1,Nat.size_le.mp h.2.2⟩

structure Layout (M : Machine states alphabet) (n : ℕ) where
  inputEnd : Exact (wordBits M n) (n+1)
  inputSize : Exact (wordBits M n) (n+2)
  alphabetSize : Exact (wordBits M n) alphabet
  workSizeWord : Exact (wordBits M n) (workSize M n)
  tapeRadix : Exact (wordBits M n) (alphabet^workSize M n)
  workRadix : Exact (wordBits M n) (workSize M n*alphabet^workSize M n)
  inputRadix : Exact (wordBits M n) ((n+2)*(workSize M n*alphabet^workSize M n))
  vertices : Exact (wordBits M n) (vertexCount M n)
  guards : Exact (wordBits M n) (vertexCount M n+2)
  cells : Exact (wordBits M n) (vertexCount M n+3)

/-- The input length is a single counter. The logarithm is Lean's binary
`Nat.log2`, unlike the recursive definition of `Nat.size`. -/
def layout (M : Machine states alphabet) (n : ℕ) : Layout M n :=
  let w := wordBits M n
  let one : Exact w 1 := exactOne (width_pos M n)
  let inputEnd : Exact w (n+1) :=
    exactAdd (exactWord (scalar_fit M n n (by simp))) one (scalar_fit M n (n+1) (by simp))
  let inputSize : Exact w (n+2) :=
    exactAdd (a:=n+1) (b:=1) inputEnd one (scalar_fit M n (n+2) (by simp))
  let a : Exact w alphabet := exactWord (scalar_fit M n alphabet (by simp))
  let s : Exact w (workSize M n) :=
    exactMul (exactWord (scalar_fit M n M.factor (by simp)))
      (exactWord (scalar_fit M n (logWidth n) (by simp)))
      (scalar_fit M n (workSize M n) (by simp))
  let r : Exact w (alphabet^s.val.val) := exactPower a (width_pos M n) s.val.val (by
    rw [s.property]
    exact scalar_fit M n (alphabet^workSize M n) (by simp)) s.val.isLt
  let r' : Exact w (alphabet^workSize M n) := ⟨r.val,r.property.trans (congrArg (alphabet^·) s.property)⟩
  let c : Exact w (workSize M n*alphabet^workSize M n) :=
    exactMul s r' (radix_fit M n).1
  let h : Exact w ((n+2)*(workSize M n*alphabet^workSize M n)) :=
    exactMul inputSize c (radix_fit M n).2.1
  let v : Exact w (vertexCount M n) :=
    exactAdd (exactMul (exactWord (scalar_fit M n states (by simp))) h (radix_fit M n).2.2)
      one (vertex_fit M n)
  let u : Exact w (vertexCount M n+1) := exactAdd v one (scalar_fit M n (vertexCount M n+1) (by simp))
  let g : Exact w (vertexCount M n+2) := exactAdd (a:=vertexCount M n+1) (b:=1) u one (scalar_fit M n (vertexCount M n+2) (by simp))
  let cells : Exact w (vertexCount M n+3) := exactAdd (a:=vertexCount M n+2) (b:=1) g one (cells_fit M n)
  ⟨inputEnd,inputSize,a,s,r',c,h,v,g,cells⟩

end Grid.LogGraph.Run
