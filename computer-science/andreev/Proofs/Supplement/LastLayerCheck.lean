import PairFrame
import ShortRead

namespace Andreev.ShortTour

open Andreev.Cuts Andreev.Direct Andreev.VNP

theorem check_ends {B d M : ℕ} {X I : Type} {u : X → I → Bool}
    (fit : M < 2^d) (z : X → Fin M → Fin M → Bool) (x : X → Position d → ℕ)
    (bits : ∀ i j, Checks u 0 (fun y => z y i j = true))
    (scan : ∀ i, PairScan u B (2^d) (fun y => x y i)) :
    Checks u (100 * (M * M + 2^d + 1)) (fun y => Ends fit (z y) (x y)) := by
  have sources (i : Position d) :
      Checks u 9 (fun y => x y i / 2^d = cityTarget d M i.val) :=
    (scan i).1.reads (cityTarget d M i.val)
  have arcs (ij : Fin M × Fin M) : Checks u 23
      (fun y => z y ij.1 ij.2 = decide (x y (indexOf fit ij.1) % 2^d = ij.2.val + 1)) := by
    have bit := bits ij.1 ij.2
    have dest := (scan (indexOf fit ij.1)).2.reads (ij.2.val + 1)
    refine ((bit.and dest).or (bit.not.and dest.not)).congr ?_
    intro y
    cases z y ij.1 ij.2 <;> by_cases h : x y (indexOf fit ij.1) % 2^d = ij.2.val + 1 <;>
      simp [h]
  refine (((Checks.all sources).and (Checks.all arcs)).mono ?_).congr ?_
  · simp only [Position, Fintype.card_fin, Fintype.card_prod]
    have square_nonneg : 0 ≤ M * M := Nat.zero_le _
    omega
  · intro y
    simp only [Ends, Prod.forall]

#print axioms Andreev.ShortTour.check_ends

end Andreev.ShortTour
