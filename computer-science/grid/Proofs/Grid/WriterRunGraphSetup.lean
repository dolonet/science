import Grid.WriterRunGraphALU
import Grid.WriterRunAttach

/-! Compute the graph's mixed-radix layout on the bounded ALU. Exact
word indices are propagated through the actual result and erased when
the program runs. Earlier layout words stay live while a field is built. -/
namespace Grid.WriterRun.Graph
open Grid.LogGraph Grid.LogGraph.Run Grid.LogGraph.Tape Program
variable {states alphabet : ℕ}

private def exactA {w a b : ℕ} (x : Exact w a) (y : Exact w b) (h : a+b < 2^w) :
    Program w (Exact w (a+b)) :=
  attach (GraphALU.add x.val y.val) (fun u => u.val = a+b) (by
    rw [GraphALU.add_value _ _ (by simpa only [x.property,y.property] using h)]
    dsimp only
    rw [Grid.LogGraph.Run.add_value,x.property,y.property])

private theorem exactA_within {w a b : ℕ} (x : Exact w a) (y : Exact w b) (h : a+b < 2^w) :
    Within (exactA x y h) (2*w+1) := attach_within _ _ _ (GraphALU.add_within _ _)

private def exactM {w a b : ℕ} (x : Exact w a) (y : Exact w b) (h : a*b < 2^w) :
    Program w (Exact w (a*b)) :=
  attach (GraphALU.mul x.val y.val) (fun u => u.val = a*b) (by
    rw [GraphALU.mul_value _ _ (by simpa only [x.property,y.property] using h)]
    dsimp only
    rw [Grid.LogGraph.Run.mul_value,x.property,y.property])

private theorem exactM_within {w a b : ℕ} (x : Exact w a) (y : Exact w b) (h : a*b < 2^w) :
    Within (exactM x y h) (5*w+1) := attach_within _ _ _ (GraphALU.mul_within _ _)

private def exactP {w b : ℕ} (a : Exact w b) (hw : 0 < w) (hb : 0 < b) (j : ℕ)
    (h : b^j < 2^w) (hj : j < 2^w) : Program w (Exact w (b^j)) :=
  attach (GraphALU.pow a.val (one hw) j) (fun u => u.val = b^j) (by
    rw [GraphALU.pow_value _ _ _ (by rw [a.property]; exact hb)
      (by change 1*a.val.val^j < 2^w; rwa [one_mul,a.property]) hj]
    dsimp only
    rw [power_value]
    change 1*a.val.val^j = _
    rw [one_mul,a.property])

private theorem exactP_within {w b : ℕ} (a : Exact w b) (hw : 0 < w) (hb : 0 < b) (j : ℕ)
    (h : b^j < 2^w) (hj : j < 2^w) : Within (exactP a hw hb j h hj) (8*w+1) :=
  attach_within _ _ _ (GraphALU.pow_within _ _ _)

def layoutProgram (M : Machine states alphabet) (n : ℕ) : Program (wordBits M n) (Layout M n) := do
  let w := wordBits M n
  let one : Exact w 1 := exactOne (width_pos M n)
  let inputEnd ← exactA (exactWord (scalar_fit M n n (by simp))) one (scalar_fit M n (n+1) (by simp))
  let inputSize ← GraphALU.hold [inputEnd.val] (exactA inputEnd one (scalar_fit M n (n+2) (by simp)))
  let a : Exact w alphabet := exactWord (scalar_fit M n alphabet (by simp))
  let s ← GraphALU.hold [inputEnd.val,inputSize.val,a.val] (exactM
    (exactWord (scalar_fit M n M.factor (by simp))) (exactWord (scalar_fit M n (logWidth n) (by simp)))
    (scalar_fit M n (workSize M n) (by simp)))
  let r ← GraphALU.hold [inputEnd.val,inputSize.val,a.val,s.val] (exactP a (width_pos M n)
    (Nat.zero_lt_of_lt M.blank.isLt) s.val.val (by rw [s.property]; exact scalar_fit M n (alphabet^workSize M n) (by simp)) s.val.isLt)
  let r' : Exact w (alphabet^workSize M n) := ⟨r.val,r.property.trans (congrArg (alphabet^·) s.property)⟩
  let c ← GraphALU.hold [inputEnd.val,inputSize.val,a.val,s.val,r'.val] (exactM s r' (radix_fit M n).1)
  let h ← GraphALU.hold [inputEnd.val,inputSize.val,a.val,s.val,r'.val,c.val]
    (exactM inputSize c (radix_fit M n).2.1)
  let total ← GraphALU.hold [inputEnd.val,inputSize.val,a.val,s.val,r'.val,c.val,h.val]
    (exactM (exactWord (scalar_fit M n states (by simp))) h (radix_fit M n).2.2)
  let v ← GraphALU.hold [inputEnd.val,inputSize.val,a.val,s.val,r'.val,c.val,h.val]
    (exactA total one (vertex_fit M n))
  let u ← GraphALU.hold [inputEnd.val,inputSize.val,a.val,s.val,r'.val,c.val,h.val,v.val]
    (exactA v one (scalar_fit M n (vertexCount M n+1) (by simp)))
  let g ← GraphALU.hold [inputEnd.val,inputSize.val,a.val,s.val,r'.val,c.val,h.val,v.val]
    (exactA u one (scalar_fit M n (vertexCount M n+2) (by simp)))
  let cells ← GraphALU.hold [inputEnd.val,inputSize.val,a.val,s.val,r'.val,c.val,h.val,v.val,g.val]
    (exactA g one (cells_fit M n))
  pure ⟨inputEnd,inputSize,a,s,r',c,h,v,g,cells⟩

private theorem sameExact {w n : ℕ} (a b : Exact w n) : a = b :=
  Subtype.ext (Fin.ext (a.property.trans b.property.symm))

theorem layoutProgram_value (M : Machine states alphabet) (n : ℕ) :
    (layoutProgram M n).value = Grid.LogGraph.Run.layout M n := by
  generalize (layoutProgram M n).value = A
  generalize Grid.LogGraph.Run.layout M n = B
  cases A
  cases B
  congr 1 <;> apply sameExact

set_option maxHeartbeats 500000 in
theorem layoutProgram_within (M : Machine states alphabet) (n : ℕ) :
    Within (layoutProgram M n) (16*wordBits M n+1) := by
  unfold layoutProgram
  apply then_within (Program.widen (exactA_within _ _ _) (by omega))
  apply then_within (Program.widen (GraphALU.hold_within _ _ (exactA_within _ _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  apply then_within (Program.widen (GraphALU.hold_within _ _ (exactM_within _ _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  apply then_within (Program.widen (GraphALU.hold_within _ _ (exactP_within _ _ _ _ _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  apply then_within (Program.widen (GraphALU.hold_within _ _ (exactM_within _ _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  apply then_within (Program.widen (GraphALU.hold_within _ _ (exactM_within _ _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  apply then_within (Program.widen (GraphALU.hold_within _ _ (exactM_within _ _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  apply then_within (Program.widen (GraphALU.hold_within _ _ (exactA_within _ _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  apply then_within (Program.widen (GraphALU.hold_within _ _ (exactA_within _ _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  apply then_within (Program.widen (GraphALU.hold_within _ _ (exactA_within _ _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  apply then_within (Program.widen (GraphALU.hold_within _ _ (exactA_within _ _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  exact Program.widen (done_within _) (Nat.zero_le _)

end Grid.WriterRun.Graph
