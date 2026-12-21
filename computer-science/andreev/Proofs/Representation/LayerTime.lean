import LayerLayout

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {m n : I → ℕ}

theorem WordTime.min (hm : WordTime x (fun k => marks (m k)))
    (hn : WordTime x (fun k => marks (n k))) :
    WordTime x (fun k => marks (min (m k) (n k))) := by
  refine ((hm.le hn).cond hm hn).congr (fun _ => rfl) ?_
  intro k
  by_cases h : m k ≤ n k
  · simp [h, min_eq_left h]
  · simp [h, min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]

#print axioms WordTime.min

end Andreev.Bit

namespace Andreev.Unroll

open Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {L m n t j a T i : I → ℕ}

theorem layerSize_time (b : ℕ) (hL : WordTime x (fun k => marks (L k))) :
    WordTime x (fun k => marks (layerSize b (L k))) :=
  (WordTime.fixed x (marks b)).mul (hL.add (WordTime.fixed x (marks 1)))

theorem basePos_time (b : ℕ) (hL : WordTime x (fun k => marks (L k)))
    (ht : WordTime x (fun k => marks (t k))) :
    WordTime x (fun k => marks (basePos b (L k) (t k))) :=
  (layerSize_time b hL).mul ht

theorem bitPos_time (b : ℕ) (hL : WordTime x (fun k => marks (L k)))
    (ht : WordTime x (fun k => marks (t k))) (hj : WordTime x (fun k => marks (j k)))
    (ha : WordTime x (fun k => marks (a k))) :
    WordTime x (fun k => marks (bitPos b (L k) (t k) (j k) (a k))) :=
  ((basePos_time b hL ht).add ((WordTime.fixed x (marks b)).mul hj)).add ha

theorem timePos_time (b : ℕ) (hL : WordTime x (fun k => marks (L k)))
    (hi : WordTime x (fun k => marks (i k))) :
    WordTime x (fun k => marks (timePos b (L k) (i k))) :=
  hi.div (layerSize_time b hL)

theorem colPos_time (b : ℕ) (hL : WordTime x (fun k => marks (L k)))
    (hi : WordTime x (fun k => marks (i k))) :
    WordTime x (fun k => marks (colPos b (L k) (i k))) :=
  (hi.mod (layerSize_time b hL)).div (WordTime.fixed x (marks b))

theorem symPos_time (b : ℕ) (hL : WordTime x (fun k => marks (L k)))
    (hi : WordTime x (fun k => marks (i k))) :
    WordTime x (fun k => marks (symPos b (L k) (i k))) :=
  (hi.mod (layerSize_time b hL)).mod (WordTime.fixed x (marks b))

theorem seedPort_time (hm : WordTime x (fun k => marks (m k)))
    (hn : WordTime x (fun k => marks (n k))) (hj : WordTime x (fun k => marks (j k))) :
    WordTime x (fun k => marks (seedPort (m k) (n k) (j k))) := by
  refine ((hj.lt hm).cond hn ((hj.sub hm).min hn)).congr (fun _ => rfl) ?_
  intro k
  by_cases h : j k < m k <;> simp [h, seedPort]

private theorem locate_time (d : ℕ) (u : Slot d)
    (hj : WordTime x (fun k => marks (j k))) :
    WordTime x (fun k => marks (locate d (j k) u)) := by
  rcases u with _ | u | u
  · exact hj
  · exact WordTime.fixed x (marks u.val)
  · exact (WordTime.fixed x (marks d)).add (hj.sub (WordTime.fixed x (marks u.val)))

theorem zone_time (d : ℕ) (hj : WordTime x (fun k => marks (j k))) :
    WordTime x (fun k => [zone d (j k)]) :=
  finSymbol_time (hj.min (WordTime.fixed x (marks (2*d))))

theorem rowPort_time {b d : ℕ} (u : Port d b)
    (hL : WordTime x (fun k => marks (L k))) (hm : WordTime x (fun k => marks (m k)))
    (hn : WordTime x (fun k => marks (n k))) (ht : WordTime x (fun k => marks (t k)))
    (hj : WordTime x (fun k => marks (j k))) :
    WordTime x (fun k => marks (rowPort (L k) (m k) (n k) (t k) (j k) u)) := by
  have one := WordTime.fixed x (marks 1)
  have prev := bitPos_time b hL (ht.sub one) ((locate_time d u.1 hj).min hL)
    (WordTime.fixed x (marks u.2.val))
  have test : WordTime x (fun k => [decide (t k = 0)]) := by
    simpa only [Nat.le_zero] using ht.le (WordTime.fixed x (marks 0))
  refine (test.cond (seedPort_time hm hn hj) ((hn.add one).add prev)).congr
    (fun _ => rfl) ?_
  intro k
  by_cases h : t k = 0 <;> simp [h, rowPort]

theorem programPort_time {b d : ℕ} (u : Port d b)
    (hL : WordTime x (fun k => marks (L k))) (hm : WordTime x (fun k => marks (m k)))
    (hn : WordTime x (fun k => marks (n k))) (hT : WordTime x (fun k => marks (T k)))
    (hi : WordTime x (fun k => marks (i k))) :
    WordTime x (fun k => marks (programPort (L k) (m k) (n k) (T k) (i k) u)) := by
  have one := WordTime.fixed x (marks 1)
  have test := hi.lt (basePos_time b hL (hT.add one))
  have row := rowPort_time u hL hm hn (timePos_time b hL hi) (colPos_time b hL hi)
  have last := bitPos_time b hL hT (WordTime.fixed x (marks 0))
    (WordTime.fixed x (marks u.2.val))
  refine (test.cond row ((hn.add one).add last)).congr (fun _ => rfl) ?_
  intro k
  by_cases h : i k < basePos b (L k) (T k + 1) <;> simp [h, programPort]

#print axioms Andreev.Unroll.layerSize_time
#print axioms Andreev.Unroll.basePos_time
#print axioms Andreev.Unroll.bitPos_time
#print axioms Andreev.Unroll.timePos_time
#print axioms Andreev.Unroll.colPos_time
#print axioms Andreev.Unroll.symPos_time
#print axioms Andreev.Unroll.seedPort_time
#print axioms Andreev.Unroll.zone_time
#print axioms Andreev.Unroll.rowPort_time
#print axioms Andreev.Unroll.programPort_time

end Andreev.Unroll
