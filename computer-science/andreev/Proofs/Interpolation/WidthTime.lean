import MatchWord

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {d h : I → ℕ}

theorem WordTime.twoBelow
    (width : WordTime x (fun i => marks (portWidth (d i))))
    (height : WordTime x (fun i => marks (h i))) (le : ∀ i, h i ≤ d i) :
    WordTime x (fun i => marks (2 ^ (h i))) := by
  obtain ⟨p, bound⟩ := width.size
  refine WordTime.powBounded p (WordTime.fixed x (marks 2)) height (fun _ => by decide) ?_
  intro i
  calc
    2 ^ h i ≤ 2 ^ d i := Nat.pow_le_pow_right (by decide) (le i)
    _ = 1 * 2 ^ d i := (one_mul _).symm
    _ ≤ portWidth (d i) := Nat.mul_le_mul (by decide) le_rfl
    _ ≤ p.eval (x i).length := by simpa only [marks_length] using bound i

theorem WordTime.portBelow
    (width : WordTime x (fun i => marks (portWidth (d i))))
    (height : WordTime x (fun i => marks (h i))) (le : ∀ i, h i ≤ d i) :
    WordTime x (fun i => marks (portWidth (h i))) :=
  (WordTime.fixed x (marks 4)).mul (width.twoBelow height le)

theorem portWidth_mono {h d : ℕ} (le : h ≤ d) : portWidth h ≤ portWidth d :=
  Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) le)

#print axioms WordTime.twoBelow
#print axioms WordTime.portBelow
#print axioms portWidth_mono

end Andreev.Bit
