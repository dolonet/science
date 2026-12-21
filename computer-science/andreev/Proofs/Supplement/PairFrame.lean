import SortedPayload
import PacketTrace

namespace Andreev.ShortTour

open Andreev.Direct Andreev.Cuts

variable {d M : ℕ}

abbrev Sheet (d : ℕ) := TimeIndex d → Position d → ℕ

def Starts (path : Fin M ↪ Position d) (root : Fin M) (x : Position d → ℕ) : Prop :=
  (∀ j, 0 < x (path j) / 2^d ∧ x (path j) / 2^d ≤ M ∧
    x (path j) % 2^d = x (path (finRotate M j)) / 2^d ∧
    (j.val = 0 → x (path j) / 2^d = root.val+1)) ∧
  (∀ i, (¬ ∃ j, path j = i) → x i = 0)

def Steps (hd : 0 < d) (x : Sheet d) : Prop :=
  ∀ t : Fin (d^2), ∀ i, x t.succ i = stepValues hd t.val (x t.castSucc) i

def sheetOf (d : ℕ) (f : ℕ → ℕ) : Sheet d :=
  fun t i => history d f t.val i.val

def indexOf (fit : M < 2^d) (u : Fin M) : Position d :=
  ⟨2^d-M+u.val,by omega⟩

def Ends (fit : M < 2^d) (z : Fin M → Fin M → Bool) (x : Position d → ℕ) : Prop :=
  (∀ i, x i / 2^d = cityTarget d M i.val) ∧
    ∀ u w, z u w = decide (x (indexOf fit u) % 2^d = w.val + 1)

def Pass (hd : 0 < d) (fit : M < 2^d) (path : Fin M ↪ Position d) (root : Fin M)
    (z : Fin M → Fin M → Bool) (x : Sheet d) : Prop :=
  Starts path root (x 0) ∧ Steps hd x ∧ Ends fit z (x (Fin.last (d^2)))

theorem sheet_last (hd : 0 < d) (f : ℕ → ℕ) (i : Position d) :
    sheetOf d f (Fin.last (d^2)) i = sortLayers d f i.val := by
  change history d f (d^2) i.val = _
  rw [sort_schedule hd]

#print axioms sheet_last

end Andreev.ShortTour
