import CompactConstruction
import FamilyCompactPrescribed

namespace Andreev.Bit.Compact

open Andreev.Unroll Andreev.Network Andreev.Projection

/-- Lemma 16 and Theorem 4 with the same circuit family and the same
compact programs. The size bound for a fixed setting is uniform even
when that setting was never issued by the compiler. -/
theorem prescribed_universal :
    ∃ (v : Family) (w : Construction) (B : ℕ),
      0 < v.constant ∧ UniversalOrder v w ∧
      (∀ s : CircuitSize, familyCount s = count s.val (networkDepth s.val)) ∧
      (∀ i : ToProgram, ∀ x : Fin i.size.val → Bool,
        (v.circuit i.size).accepted (Fin.append i.compactBits x) ↔
          i.c.accepted (fun a => x (Fin.castLE i.inputs a)) ∧
            ∀ a : Fin i.size.val, i.n ≤ a.val → x a = false) ∧
      (∀ s : CircuitSize, ∀ σ : Fin (familyCount s) → Bool, ∃ g ≤ B * s.val,
        ∃ c : RawCircuit s.val g, ∀ x, c.accepted x ↔
          (v.circuit s).accepted (Fin.append σ x)) := by
  obtain ⟨v⟩ := family
  obtain ⟨w,h,order⟩ := v.prescribed
  obtain ⟨B,hB⟩ := linear
  exact ⟨v,w,B,h,order,familyCount_eq,v.realizes,v.fixed hB⟩

#print axioms prescribed_universal

end Andreev.Bit.Compact
