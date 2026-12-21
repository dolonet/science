import PairScan
import PairFrame

namespace Andreev.ShortTour

open Andreev.VNP Andreev.Direct

variable {B P d : ℕ} {X I : Type} {u : X → I → Bool}

private theorem choose_pair {a b c p q : X → ℕ}
    (ha : PairScan u B P a) (hb : PairScan u B P b) (hc : PairScan u B P c)
    (hp : PairScan u B P p) (hq : PairScan u B P q) :
    Checks u (20000*(B+1)^2) (fun x => c x = if a x < b x then p x else q x) := by
  refine ((((ha.lt hb).and (hc.same hp)).or ((ha.lt hb).not.and (hc.same hq))).mono ?_).congr ?_
  · nlinarith [Nat.zero_le B, Nat.zero_le (B^2)]
  · intro x
    by_cases h : a x < b x <;> simp [h]

private theorem check_site (hd : 0 < d) (x : X → Sheet d)
    (scan : ∀ t i, PairScan u B (2^d) (fun y => x y t i))
    (t : Fin (d^2)) (i : Position d) :
    Checks u (20000*(B+1)^2)
      (fun y => x y t.succ i = stepValues hd t.val (x y t.castSucc) i) := by
  by_cases live : levelAt d t.val < groupAt d t.val
  · have a := scan t.castSucc (lowSite hd t.val i)
    have b := scan t.castSucc (highSite hd t.val i)
    by_cases lo : i = lowSite hd t.val i
    · refine (choose_pair a b (scan t.succ i) a b).congr ?_
      intro y
      simp only [stepValues, if_pos live, if_pos lo]
      split
      · next h => rw [min_eq_left h.le]
      · next h => rw [min_eq_right (le_of_not_gt h)]
    · refine (choose_pair a b (scan t.succ i) b a).congr ?_
      intro y
      simp only [stepValues, if_pos live, if_neg lo]
      split
      · next h => rw [max_eq_right h.le]
      · next h => rw [max_eq_left (le_of_not_gt h)]
  · simp only [stepValues, if_neg live]
    exact ((scan t.succ i).same (scan t.castSucc i)).mono (Nat.mul_le_mul_right _ (by decide))

def stepCost (d B : ℕ) := 1 + d^2 * (1 + 2^d * (20000*(B+1)^2 + 1) + 1)

theorem check_steps (hd : 0 < d) (x : X → Sheet d)
    (scan : ∀ t i, PairScan u B (2^d) (fun y => x y t i)) :
    Checks u (stepCost d B) (fun y => Steps hd (x y)) := by
  have h := Checks.all (fun t => Checks.all (check_site hd x scan t))
  simpa only [stepCost, Position, Fintype.card_fin, Steps] using h

#print axioms check_steps

end Andreev.ShortTour
