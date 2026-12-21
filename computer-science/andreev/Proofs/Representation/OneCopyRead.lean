import ReadConclusion
import CopyBound
import CopyMachine
import MachinePipe

namespace Andreev.Bit

open Andreev.Projection Andreev.Network Turing

local instance : Fintype (copyMachine.Γ copyMachine.k₁) := copyMachineStackFintype _

def decoder := pipe copyMachine readMachine id

def decoderStackFintype : ∀ i : decoder.K, Fintype (decoder.Γ i) :=
  pipe_stackFintype copyMachine readMachine id copyMachineStackFintype readMachineStackFintype

variable {K : Type} [Field K] {q k n : ℕ} {P : (Fin n → Bool) → Prop}

def decoderTime (q k n : ℕ) :=
  let L := n * (12 * (q+1)^4)
  2 * ((L + 1) * ((k+1)*q + 1)) + 1 + L + 1 + (L + 1)

/-- The only polynomial-dependent part of the input is one coefficient tape.
The fixed machine pays for fetching all requested copies, restoring the tape
and transferring the resulting stream to the Horner machine. -/
theorem one_copy_read (e : Fin q ≃ K) (w : ReadableTable K k P) (hk : k < q) :
    ∃ qs : List Request, qs.length ≤ n * (12 * (q+1)^4) ∧
      (qs.bind requestCode).length ≤ n * (12 * (q+1)^4) * ((k+1)*q+1) ∧
      ∀ f : {f : BoundedPolynomial K k // ∀ x, w.matrix x (f.val.eval x) = true},
        (inputStream (bitTape e f.val) qs).length ≤
          (n * (12 * (q+1)^4) + 1) * ((k+1)*q + 1) ∧
        Nonempty (TM2OutputsInTime decoder (inputStream (bitTape e f.val) qs)
          (some ((List.finRange n).map (w.equiv f).val)) (decoderTime q k n)) := by
  obtain ⟨t,ht,hr⟩ := decode_table e w hk
  refine ⟨t.map request, by rwa [List.length_map],
    (request_size t).trans (Nat.mul_le_mul_right _ ht), fun f => ?_⟩
  have hs := (stream_size e f.val t).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right ht 1))
  refine ⟨hs, ?_⟩
  obtain ⟨hread⟩ := hr f
  have hcopy := copy_outputs _ _ (request_in_range e f.val t)
  have run := @pipe_outputs copyMachine readMachine _ id _ _
    ((List.finRange n).map (w.equiv f).val) _
    (n * (12 * (q+1)^4) + 1) hcopy
    (by rw [List.reverse_reverse, List.map_id, fetch_pieces]; exact hread)
  refine ⟨⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩⟩
  simp only [decoderTime, List.length_reverse, List.length_map]
  omega

#print axioms decoder
#print axioms decoderStackFintype
#print axioms one_copy_read

end Andreev.Bit
