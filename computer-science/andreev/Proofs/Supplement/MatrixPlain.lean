import GateField

namespace Andreev.MatrixGate

open Andreev.Bit Andreev.Network Andreev.Unroll

/-- A prescribed field admits a readable table with singleton data lists. -/
theorem single_table {K : Type} [Field K] [Fintype K] {p a r s n m cap : ℕ}
    [Fact p.Prime] (hr : 2 ≤ r) (card : Fintype.card K = p ^ (a * r))
    (C : RawCircuit n m) (hs : 2 ≤ s) (hm : m ≤ s) (fit : r * s ^ 2 ≤ p ^ a)
    (low : r * s ^ 2 ≤ cap + 1) (gap : 2 * s ^ 2 + 1 ≤ Fintype.card K - cap) :
    ∃ T : ReadableTable K cap C.accepted, ∀ j d, (T.symbols j d).card = 1 := by
  let input : Unit → List Bool := fun _ => []
  let k : Unit → Numbering K := fun _ => Numbering.ofEquiv (Fintype.equivFin K).symm
  have fixed {B : Type} [Fintype B] (w : Unit → List B) : WordTime input w :=
    (WordTime.fixed input (w ())).congr (fun _ => rfl) (fun i => by cases i; rfl)
  have field : FieldTime input k := ⟨fixed _, fixed _, fixed _⟩
  obtain ⟨T, _, singleton⟩ := of_order (C := fun _ => C) field
    (fixed _) (fixed _) (fixed _) (fun _ => hr) (fun _ => card)
    (fixed _) (fixed _) (fun _ => hs) (fun _ => hm) (fixed _)
    (fun _ => fit) (fun _ => low) (fun _ => gap)
  exact ⟨T (), singleton ()⟩

end Andreev.MatrixGate

#print axioms Andreev.MatrixGate.single_table
