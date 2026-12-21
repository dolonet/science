import PairFrame
import ShortRead

namespace Andreev.ShortTour

open Andreev.Direct Andreev.VNP

theorem check_starts {B d M : ℕ} {X I : Type} {u : X → I → Bool}
    (base : B^4 = 2^d) (fit : M < 2^d) (path : Fin M ↪ Position d) (root : Fin M)
    (x : X → Position d → ℕ)
    (scan : ∀ i, PairScan u B (2^d) (fun y => x y i)) :
    Checks u (100000 * 2^d * (B+1)^2) (fun y => Starts path root (x y)) := by
  let c := 1000 * (B+1)^2
  have hp : 0 < 2^d := by positivity
  have hc : 1 ≤ (B+1)^2 := Nat.succ_le_of_lt (by positivity)
  have zero : Short u B (fun _ => 0) := Short.const (base.symm ▸ hp)
  have last : Short u B (fun _ => M) := Short.const (base.symm ▸ fit)
  have real (j : Fin M) : Checks u (3*c+15) (fun y =>
      0 < x y (path j) / 2^d ∧ x y (path j) / 2^d ≤ M ∧
      x y (path j) % 2^d = x y (path (finRotate M j)) / 2^d ∧
      (j.val = 0 → x y (path j) / 2^d = root.val+1)) := by
    have low := zero.lt (scan (path j)).1
    have high : Checks u (c+1) (fun y => x y (path j) / 2^d ≤ M) :=
      (last.lt (scan (path j)).1).not.congr (fun _ => Nat.not_lt)
    have link := (scan (path j)).2.same (scan (path (finRotate M j))).1
    have mark := (Checks.const (¬ j.val = 0)).or ((scan (path j)).1.reads (root.val+1))
    have mark' : Checks u 11 (fun y => j.val = 0 → x y (path j) / 2^d = root.val+1) :=
      mark.congr (fun _ => by by_cases h : j.val = 0 <;> simp [h])
    exact (low.and (high.and (link.and mark'))).mono (by dsimp [c]; omega)
  have pad (i : Position d) : Checks u 21 (fun y =>
      (¬ ∃ j, path j = i) → x y i = 0) := by
    classical
    have zeros := ((scan i).1.reads 0).and ((scan i).2.reads 0)
    refine ((Checks.const (∃ j, path j = i)).or zeros).congr ?_
    intro y
    by_cases present : ∃ j, path j = i
    · simp [present]
    · simp only [present, false_or, not_false_eq_true, true_implies]
      constructor
      · rintro ⟨quotient, remainder⟩
        simpa [quotient, remainder] using (Nat.mod_add_div (x y i) (2^d)).symm
      · intro h
        simp [h]
  refine ((Checks.all real).and (Checks.all pad)).mono ?_
  simp only [Fintype.card_fin]
  have bound := Nat.mul_le_mul_right (3*c+15+1) fit.le
  dsimp [c] at *
  nlinarith [Nat.mul_pos hp (show 0 < (B+1)^2 by positivity),
    Nat.mul_le_mul_left (2^d) hc]

#print axioms Andreev.ShortTour.check_starts

end Andreev.ShortTour
