import ReadSpec
import PrescribedRead
import WordStream

namespace Andreev.Bit

open Andreev.Projection Andreev.Network Turing Polynomial

local instance : Fintype (copyMachine.Γ copyMachine.k₁) := copyMachineStackFintype _

private theorem canonicalDecoder (s : ReadSpec) (f : s.Fits) :
    Nonempty (TM2OutputsInTime decoder (inputStream (s.coefficients f) s.queries)
      (some (s.answers f)) (decoderTime s.q s.k s.n)) := by
  let rows := (List.finRange s.n).reverse
  let pieces := script s.e s.w rows
  let L := s.n * (12 * (s.q + 1)^4)
  have size : pieces.length ≤ L := by
    simpa [pieces, rows, L] using script_length s.e s.w rows s.lt
  have read := readMachine_outputs (instructions_run s.e s.w f rows)
  have output : (rows.map (s.w.equiv f).val).reverse = s.answers f := by
    simp [rows, ReadSpec.answers, List.map_reverse]
  have filledSize : (code (instructions s.e s.w f.val rows)).length = pieces.length := by
    have h := congrArg List.length (fill_script s.e s.w f.val rows)
    simpa [pieces] using h.symm
  have hread : TM2OutputsInTime readMachine (pieces.map (fill s.e f.val))
      (some (s.answers f)) (L + 1) := by
    rw [show pieces.map (fill s.e f.val) = code (instructions s.e s.w f.val rows) from
      fill_script s.e s.w f.val rows, ← output]
    exact ⟨read.toEvalsTo, read.steps_le_m.trans
      (Nat.add_le_add_right (filledSize ▸ size) 1)⟩
  have hcopy := copy_outputs _ _ (request_in_range s.e f.val pieces)
  have run := @pipe_outputs copyMachine readMachine _ id _ _
    (s.answers f) _ (L + 1) hcopy
    (by rw [List.reverse_reverse, List.map_id, fetch_pieces]; exact hread)
  refine ⟨⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩⟩
  simp only [decoderTime, List.length_reverse, List.length_map]
  change _ ≤ 2 * ((L + 1) * ((s.k + 1) * s.q + 1)) + 1 + L + 1 + (L + 1)
  have hs := (stream_size s.e f.val pieces).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right size 1))
  omega

/-- Execute the canonical query list using a single coefficient tape. -/
theorem executeQueries :
    WordTime (fun t : (s : ReadSpec) × s.Fits =>
      inputStream (t.1.coefficients t.2) t.1.queries) (fun t => t.1.answers t.2) := by
  have reversed : WordTime (fun t : (s : ReadSpec) × s.Fits =>
      inputStream (t.1.coefficients t.2) t.1.queries) (fun t => (t.1.answers t.2).reverse) := by
    refine ⟨decoder, decoderStackFintype, Equiv.refl Glyph, Equiv.refl Bool,
      C 96 * (X + 1)^7, ?_⟩
    rintro ⟨s, f⟩
    let word := inputStream (s.coefficients f) s.queries
    have hn : s.n ≤ s.q := by
      simpa using Fintype.card_le_of_embedding (s.w.address.trans s.e.symm.toEmbedding)
    have hq : s.q ≤ word.length := by
      have h := Nat.le_mul_of_pos_left s.q (show 0 < s.k + 1 by omega)
      simp only [word, inputStream, ReadSpec.coefficients, List.length_append,
        List.length_map, List.length_reverse, bitTape_length]
      omega
    have hpow : 96 * (s.q + 1)^7 ≤ 96 * (word.length + 1)^7 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hq 1) _)
    change (s.answers f).reverse.length ≤ (C 96 * (X + 1)^7).eval word.length ∧
      Nonempty (TM2OutputsInTime decoder (word.map (Equiv.refl Glyph))
        (some ((s.answers f).reverse.reverse.map (Equiv.refl Bool)))
        ((C 96 * (X + 1)^7).eval word.length))
    rw [List.reverse_reverse]
    have mapRefl {A : Type} (xs : List A) : xs.map (Equiv.refl A) = xs := List.map_id xs
    rw [mapRefl word, mapRefl (s.answers f)]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
    refine ⟨?_, ?_⟩
    · simp only [List.length_reverse, ReadSpec.answers, List.length_map, List.length_finRange]
      have hp := Nat.pow_le_pow_right (show 0 < word.length + 1 by omega) (by decide : 1 ≤ 7)
      rw [pow_one] at hp
      omega
    · obtain ⟨run⟩ := canonicalDecoder s f
      exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans ((decoder_time_bound s.lt hn).trans hpow)⟩⟩
  exact (reversed.trans (WordTime.reverse _)).congr (fun _ => rfl)
    (fun _ => List.reverse_reverse _)

#print axioms executeQueries

end Andreev.Bit
