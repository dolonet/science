import Grid.TimeCircuitPolynomial

namespace Grid.TimeCircuit
open Grid.Complexity.CookTableau Grid.Complexity.Guard Grid.Complexity.Stream
variable {q a r : ℕ} {M : Machine q a r}

def Gate.references {m : ℕ} : Gate m → List (Fin m)
  | .const _ => []
  | .both a b | .either a b => [a,b]

theorem references_earlier {m : ℕ} (C : Circuit m) (i : Fin m) :
    (Gate.references (C.gate i)).length ≤ 2 ∧
    ∀ j ∈ Gate.references (C.gate i), j.val < i.val := by
  have he := C.ordered i
  cases h : C.gate i with
  | const b => simp [Gate.references]
  | both a b | either a b =>
    rw [h] at he
    have hh : a < i ∧ b < i := he
    refine ⟨le_rfl, ?_⟩
    intro j h
    simp [Gate.references] at h
    rcases h with rfl | rfl
    · exact hh.1
    · exact hh.2

theorem references_width {m : ℕ} (C : Circuit m) (i : Fin m) :
    ∀ j ∈ i :: Gate.references (C.gate i), Nat.size j.val ≤ Nat.size m := by
  intro j _
  exact Nat.size_le_size j.isLt.le

/-- One emitted record is recovered directly from its output gate index.
The formula decodes a mixed-radix address and reads only local gate inputs. -/
def Deterministic.gateRecordAt (D : Deterministic M) (input : List (Fin a))
    (T : ℕ) (b : Bool) (i : Fin (gateCount (alphabetSize q a) (band input.length T) T)) :
    Record :=
  let C := D.bandModel input T
  gateRecord b i (nodeGate C ((addrIndex (alphabetSize q a) (band input.length T) T).symm i))

theorem emitted_records (D : Deterministic M) (input : List (Fin a)) (T : ℕ) (b : Bool) :
    let m := gateCount (alphabetSize q a) (band input.length T) T
    let C := D.realizingCircuit input T
    recordsCircuit b C = preamble m 0 ++
      ((Tag.finish (!b), load m 0 0 C.out.val 0 0) ::
       (List.finRange m).map (D.gateRecordAt input T b)) := rfl

theorem emitted_record_budget (D : Deterministic M) (input : List (Fin a)) (T : ℕ) (b : Bool) :
    let m := gateCount (alphabetSize q a) (band input.length T) T
    within (m+4) (recordsCircuit b (D.realizingCircuit input T)) :=
  circuit_space b (D.realizingCircuit input T)

theorem emitted_record_count (D : Deterministic M) (input : List (Fin a)) (T : ℕ) (b : Bool) :
    (recordsCircuit b (D.realizingCircuit input T)).length =
      2 * gateCount (alphabetSize q a) (band input.length T) T + 4 := by
  simp [recordsCircuit, preamble, List.length_finRange]
  omega

end Grid.TimeCircuit
