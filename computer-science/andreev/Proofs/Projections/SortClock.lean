import BatcherSort
import LayerBound

namespace Andreev.Direct

def groupAt (d t : ℕ) := t/d+1

def levelAt (d t : ℕ) := d-1-t%d

def clockStep (d t : ℕ) (x : ℕ → ℕ) :=
  if levelAt d t < groupAt d t then compareLayer (groupAt d t) (levelAt d t) x else x

def history (d : ℕ) (x : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => x
  | t+1 => clockStep d t (history d x t)

theorem history_bound {d m : ℕ} (hd : 0 < d) {x : ℕ → ℕ} (bound : ∀ i, i < 2^d → x i ≤ m)
    (t : ℕ) : ∀ i, i < 2^d → history d x t i ≤ m := by
  induction t with
  | zero => exact bound
  | succ t ih =>
    rw [history,clockStep]
    split
    · exact compare_bound (show levelAt d t < d by unfold levelAt; omega) _ ih
    · exact ih

#print axioms history_bound

end Andreev.Direct
