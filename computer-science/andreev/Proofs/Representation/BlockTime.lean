import BlockSpec
import BlockAddress
import WordArith
import WordCompare
import WordLookup

namespace Andreev.Unroll

open Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n g r t i a j : I → ℕ} {s : ℕ} {v : I → Fin s}

theorem total_time (hn : WordTime x (fun k => marks (n k)))
    (hg : WordTime x (fun k => marks (g k)))
    (hr : WordTime x (fun k => marks (r k))) :
    WordTime x (fun k => marks (total (n k) (g k) (r k))) :=
  (hn.add (WordTime.fixed x (marks 1))).add (hg.mul hr)

theorem atGate_time (hn : WordTime x (fun k => marks (n k)))
    (hg : WordTime x (fun k => marks (g k)))
    (ht : WordTime x (fun k => marks (t k)))
    (hi : WordTime x (fun k => marks (i k))) :
    WordTime x (fun k => marks (atGate (n k) (g k) (t k) (i k))) :=
  ((hn.add (WordTime.fixed x (marks 1))).add (hg.mul ht)).add hi

theorem lastGate_time (hn : WordTime x (fun k => marks (n k)))
    (hg : WordTime x (fun k => marks (g k)))
    (ht : WordTime x (fun k => marks (t k))) :
    WordTime x (fun k => marks (lastGate (n k) (g k) (t k))) :=
  atGate_time hn hg ht (hg.sub (WordTime.fixed x (marks 1)))

theorem wire_time (hn : WordTime x (fun k => marks (n k)))
    (hg : WordTime x (fun k => marks (g k)))
    (ha : WordTime x (fun k => marks (a k))) :
    WordTime x (fun k => marks (wire (n k) (g k) (a k))) := by
  have offset := ha.sub (hn.add (WordTime.fixed x (marks 1)))
  refine ((ha.le hn).cond ha (lastGate_time hn hg offset)).congr (fun _ => rfl) ?_
  intro k
  by_cases h : a k ≤ n k <;> simp [h, wire]

theorem whichBlock_time (hn : WordTime x (fun k => marks (n k)))
    (hg : WordTime x (fun k => marks (g k)))
    (hj : WordTime x (fun k => marks (j k))) :
    WordTime x (fun k => marks (whichBlock (n k) (g k) (j k))) :=
  (hj.sub (hn.add (WordTime.fixed x (marks 1)))).div hg

theorem withinBlock_time (hn : WordTime x (fun k => marks (n k)))
    (hg : WordTime x (fun k => marks (g k)))
    (hj : WordTime x (fun k => marks (j k))) :
    WordTime x (fun k => marks (withinBlock (n k) (g k) (j k))) :=
  (hj.sub (hn.add (WordTime.fixed x (marks 1)))).mod hg

theorem finSymbol_time (h : WordTime x (fun k => marks (v k).val)) :
    WordTime x (fun k => [v k]) :=
  h.trans (WordTime.ofFn (fun _ => id) v
    (WordTime.fixed (fun k => marks (v k).val) (List.ofFn id)) (WordTime.self _))

theorem finMarks_time (h : WordTime x (fun k => [v k])) :
    WordTime x (fun k => marks (v k).val) :=
  h.trans (WordTime.symbol v (fun z => marks z.val))

#print axioms total_time
#print axioms atGate_time
#print axioms lastGate_time
#print axioms wire_time
#print axioms whichBlock_time
#print axioms withinBlock_time
#print axioms finSymbol_time
#print axioms finMarks_time

end Andreev.Unroll
