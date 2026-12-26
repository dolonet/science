import Grid.CircuitRunRipple

/-! The bounded register runner agrees with the existing recognition
reduction. Its numeric width, actual outer-loop states and digit-level
ripple states can be checked independently of the size of the sink. -/
namespace Grid.CircuitRun
open Grid.TimeCircuit Grid.Complexity.CookTableau Grid.Complexity.Guard Grid.Complexity.Stream

variable {q a r : ℕ}

theorem capacity_input (S c d n : ℕ) : n.size ≤ capacity S c d n := by
  have H : n.size ≤ (n+1).size := Nat.size_le_size (Nat.le_succ n)
  have hk : 1 ≤ 2*d+2 := by omega
  have h := Nat.mul_le_mul_right (n+1).size hk
  rw [Nat.one_mul] at h
  simp only [capacity,binarySize_spec]
  omega

theorem length_pass_uses_capacity {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (j : ℕ) :
    (countInput (bits.take j) []).length ≤ capacity (alphabetSize q a) P.coefficient P.degree bits.length :=
  (input_prefix_fits bits j).trans (capacity_input ..)

theorem binary_register_reduction {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (p : Bool) :
    (produce P bits p).bind decodeStream = decodeStream (binaryCircuitBits P bits p) := by
  rw [produce_decode, binaryCircuitBits_decode]

theorem produced_length_bound {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (p : Bool)
    (out : List Bool) (h : produce P bits p = some out) :
    let S := alphabetSize q a
    let n := (bits.map P.encode).length
    let T := clock P.coefficient P.degree n
    let m := gateCount S (band n T) T
    let w := capacity S P.coefficient P.degree n
    out.length ≤ 2*w+1 + (2*m+4)*(2*(3*(w+2)+1)) := by
  rw [produce_correct] at h
  rw [← Option.some.inj h]
  dsimp only
  apply (emit_length_bound _ _ _).trans
  rw [emitted_record_count]

end Grid.CircuitRun
