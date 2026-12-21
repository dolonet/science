import ExpandOnto

namespace Andreev.Bit.Compact

private def pair64 : Fin (portWidth 0) := ⟨3,by decide⟩
private def left64 : Fin (portWidth 1) := ⟨6,by decide⟩
private def right64 : Fin (portWidth 1) := ⟨7,by decide⟩
private def step64 : Nat.succ 0 ≤ 64 := by decide
private def path64 : 0 < 2^(64-(0+1)) := by decide

private def pairNetwork : SwapNetwork where
  lambda := fun _ _ _ => false
  rho := fun _ _ _ => true
  tau := fun _ _ _ => true
  leaf := fun v j _ => decide (v = 0 ∧ j.val = 3)
  up := fun _ _ _ _ => false
  down := fun _ _ b _ => b

private noncomputable def pairProgram : Program 2 64 :=
  write (by decide) pairNetwork (fun _ _ _ => false) (fun _ => false) (fun _ => false)

/-- Pair 6,7 in block 1 at level 63 enters position 3 of both children.
The residue wraps to zero and the slot advances to one. -/
theorem pair64_layout :
    let parent := parentPort step64 path64 true pair64
    let childZero := childPort step64 path64 false pair64
    let childOne := childPort step64 path64 true pair64
    parent.j = 7 ∧ parent.cell.1.val = 2^63 ∧ parent.cell.2.val = 63 ∧
    parent.place.1.val = 0 ∧ childZero.cell.1.val = 0 ∧ childOne.cell.1.val = 1 ∧
    childZero.cell.2.val = 0 ∧ childOne.cell.2.val = 0 ∧
    childZero.place.1.val = 1 ∧ childOne.place.1.val = 1 ∧
    childZero.place.2.val = 3 ∧ childOne.place.2.val = 3 := by decide

/-- The mask on the send to child one and the return selector at child
zero are independent program coordinates in the compact table. -/
theorem pair64_panel :
    (panel pairProgram).invert step64 path64 false pair64 false = false ∧
    (panel pairProgram).invert step64 path64 true pair64 false = true ∧
    (panel pairProgram).code (childPort step64 path64 false pair64) false = 3 ∧
    (panel pairProgram).code (atLane step64 path64 left64) false = 3 ∧
    (panel pairProgram).code (atLane step64 path64 right64) false = 1 := by
  let op : ℕ → Bool → Bool → Bool := fun _ _ _ => false
  let pad : Fin 2 → Bool := fun _ => false
  have big : 2*2 < 2^64 := by decide
  change _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact read_mask big pairNetwork op pad pad step64 path64 false pair64 false
  · exact read_mask big pairNetwork op pad pad step64 path64 true pair64 false
  · exact read_leaf big pairNetwork op pad pad (portPath_valid step64 path64 false) pair64
  · exact read_return big pairNetwork op pad pad step64 path64 left64
  · exact read_return big pairNetwork op pad pad step64 path64 right64

/-- The equations of the illustrated setting for arbitrary source values
and arbitrary child return values. The left child's own return is fixed
by its leaf selector even when the local wire bypasses it. -/
theorem pair64_equations (S : Fin (portWidth 1) → Bool)
    (S₀ : Fin (portWidth 0) → Bool) (R : Bool → Fin (portWidth 0) → Bool) :
    pairNetwork.toPort.toChild 0 0 S false pair64 = S left64 ∧
    pairNetwork.toPort.toChild 0 0 S true pair64 = xor (S right64) true ∧
    pairNetwork.toPort.route 0 0 S₀ pair64 = S₀ ⟨2,by decide⟩ ∧
    returnBit (portWidth_succ 0) S R left64 (pairNetwork.toPort.ret 1 0 left64) =
      R true pair64 ∧
    returnBit (portWidth_succ 0) S R right64 (pairNetwork.toPort.ret 1 0 right64) =
      S left64 := by
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · change xor (S left64) false = S left64
    cases S left64 <;> rfl
  · rfl

end Andreev.Bit.Compact

#print axioms Andreev.Bit.Compact.pair64_layout
#print axioms Andreev.Bit.Compact.pair64_panel
#print axioms Andreev.Bit.Compact.pair64_equations
