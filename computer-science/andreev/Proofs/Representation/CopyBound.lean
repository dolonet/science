import CoefficientBits

namespace Andreev.Bit

open Andreev.Projection

variable {K : Type} [Field K] {q k : ℕ}

theorem request_size (t : List (Piece q k)) :
    ((t.map request).bind requestCode).length ≤ t.length * ((k+1)*q+1) := by
  induction t with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.cons_bind, List.length_append, List.length_cons,
      Nat.succ_mul, Nat.add_comm]
    apply Nat.add_le_add ih
    rcases a with _ | ij
    · simp [request, requestCode]
    · have h := (finProdFinEquiv ij).isLt
      simp only [request, requestCode, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil]
      omega

/-- The coefficient tape occurs once and precedes a fixed list of requests. -/
theorem stream_size (e : Fin q ≃ K) (f : BoundedPolynomial K k) (t : List (Piece q k)) :
    (inputStream (bitTape e f) (t.map request)).length ≤
      (t.length + 1) * ((k+1)*q + 1) := by
  rw [inputStream, List.length_append, List.length_append, List.length_map, List.length_reverse,
    bitTape_length, Nat.succ_mul t.length]
  simp only [List.length_map, List.length_reverse, bitTape_length, List.length_cons,
    List.length_nil]
  have := request_size t
  omega

#print axioms request_size
#print axioms stream_size

end Andreev.Bit
