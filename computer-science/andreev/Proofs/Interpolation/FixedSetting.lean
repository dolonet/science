import RootRestriction
import SourceRule
import ReturnRule
import PadRule

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Grid

theorem RootProgram.fixedPlan {s d : ℕ} (u : RootProgram s) (big : 2*s < 2^d) :
    ∃ p : GatePlan Bool s (RootVertex s d), ∀ x, p.accepted x ↔ u.accepts big x := by
  choose r hr using fun j : Fin (portWidth d) => exists_returnRule u j
  choose t ht using fun j : Fin (portWidth d) => exists_sourceRule u j
  let rules : ∀ v, RootRule s d (rootKey s d v)
    | .inl j => r j
    | .inr (.inl j) => t j
    | .inr (.inr a) => padRule u big a
  exact ⟨makePlan _ rules (.inr (.inr (Fin.last s))),
    fun x => u.planned big rules hr ht (padRule_iff u big) x⟩

def rootNumber (s d : ℕ) : Numbering (RootVertex s d) :=
  (Numbering.fin (portWidth d)).sum
    ((Numbering.fin (portWidth d)).sum (Numbering.fin (s+1)))

theorem rootSize {s d : ℕ} (hs : 2 ≤ s) (small : 2^d ≤ 6*s) (g : ℕ) :
    total s g ((rootNumber s d).size+1) ≤ (2+50*g)*s := by
  have room : (rootNumber s d).size+1 ≤ 50*s := by
    change 4*2^d + (4*2^d + (s+1)) + 1 ≤ _
    omega
  unfold total
  have mul := Nat.mul_le_mul_left g room
  rw [Nat.add_mul, Nat.mul_assoc 50, Nat.mul_left_comm 50]
  omega

/-- The factor is uniform in the program, including arbitrary inversions. -/
theorem fixed_setting_linear :
    ∃ B : ℕ, ∀ {s d : ℕ}, 2 ≤ s → ∀ big : 2*s < 2^d, 2^d ≤ 6*s →
      ∀ u : RootProgram s, ∃ m ≤ B*s, ∃ C : RawCircuit s m,
        ∀ x, C.accepted x ↔ u.accepts big x := by
  obtain ⟨g,_,make⟩ := plan_circuit_size Bool false
  refine ⟨2+50*g,?_⟩
  intro s d hs big small u
  obtain ⟨p,hp⟩ := u.fixedPlan big
  obtain ⟨c,hc⟩ := make (rootNumber s d) p
  exact ⟨_,rootSize hs small g,c,fun x => (hc x).trans (hp x)⟩

#print axioms RootProgram.fixedPlan
#print axioms rootSize
#print axioms fixed_setting_linear

end Andreev.Bit
