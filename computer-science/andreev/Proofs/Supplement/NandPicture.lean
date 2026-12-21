import Grid
import RawCircuit

namespace Andreev.Pictures

open DG285.Grid

private def node (j : Fin 3) : Node 2 j.val :=
  match j with
  | ⟨0,_⟩ => .input 0
  | ⟨1,_⟩ => .input 1
  | ⟨2,_⟩ => .binary 0 1 (fun a b => !(a && b))

def picture : Circuit 2 3 where
  node := node
  input a := Fin.castSucc a
  input_node := by intro a; fin_cases a <;> rfl
  node_input := by intro j a; fin_cases j <;> fin_cases a <;> simp [node]
  output := 2
  outputColumn := 0
  outputColumn_ne := by decide

private def bits : Fin 2 → Bool := ![true, false]

theorem picture_accepts : accepted picture bits := by
  unfold accepted
  rw [eval]
  change (!(eval picture bits 0 && eval picture bits 1)) = true
  rw [eval, eval]
  rfl

def drawing : Valid picture := ⟨layout picture bits, layout_valid picture bits picture_accepts⟩

theorem picture_cells :
    drawing.val.row = ![true,false,true] ∧
    drawing.val.record = ![⟨false,false,true⟩,⟨false,false,false⟩,⟨true,false,true⟩] := by
  have row : eval picture bits = ![true,false,true] := by
    funext j
    fin_cases j
    · rw [eval]; rfl
    · rw [eval]; rfl
    · exact picture_accepts
  refine ⟨row,?_⟩
  change (fun j => makeRecord j (eval picture bits) (picture.node j)) = _
  rw [row]
  funext j
  fin_cases j <;> rfl

/-- Only the result and argument comparisons are marked in the drawing. -/
theorem five_dots (i j : Fin 3) :
    (i = j ∨ ¬ Compare j i (!(drawing.val.row i)) (drawing.val.record j) (picture.node j)) ↔
      (i,j) ∈ ([(0,0),(1,1),(0,2),(1,2),(2,2)] : List (Fin 3 × Fin 3)) := by
  rw [picture_cells.1, picture_cells.2]
  fin_cases i <;> fin_cases j <;> simp [picture, node, Compare, predecessor]

#print axioms picture_accepts
#print axioms picture_cells
#print axioms five_dots

end Andreev.Pictures
