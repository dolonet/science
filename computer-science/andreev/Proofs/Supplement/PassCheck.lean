import FirstLayerCheck
import LastLayerCheck
import TourCost

namespace Andreev.ShortTour

open Andreev.VNP Andreev.Direct

abbrev Edges (M : ℕ) := Fin M × Fin M
abbrev Flags (d B : ℕ) := Slot d × Fin B
abbrev Choice (M d B : ℕ) := (Edges M → Bool) × (Slot d → Fin B)

variable {M d B : ℕ}

def records (hd : 0 < d) (fit : M < 2^d) (path : Fin M ↪ Position d)
    (root : Fin M) (p : Choice M d B) :=
  Pass hd fit path root (fun i j => p.1 (i,j)) (unpack p.2)

theorem check_pass (hd : 0 < d) (base : B^4 = 2^d) (fit : M < 2^d)
    (path : Fin M ↪ Position d) (root : Fin M) :
    Checks (joinRead id stamps) (passCost M d B) (records (B := B) hd fit path root) := by
  let u : Choice M d B → Edges M ⊕ Flags d B → Bool := joinRead id stamps
  let z : Choice M d B → Fin M → Fin M → Bool := fun p i j => p.1 (i,j)
  let x : Choice M d B → Sheet d := fun p => unpack p.2
  have read (a : Slot d) : Reads u 1 (fun p => p.2 a) :=
    (stamps_read (u := id) a).mono (by decide)
  have scan : ∀ t i, PairScan u B (2^d) (fun p => x p t i) :=
    unpack_scan base Prod.snd read
  have bits (i j : Fin M) : Checks u 0 (fun p => z p i j = true) :=
    Checks.bit (u := u) (Sum.inl (i,j) : Edges M ⊕ Flags d B)
  exact (check_starts base fit path root (fun p => x p 0) (scan 0)).and
    ((check_steps hd x scan).and
      (check_ends fit z (fun p => x p (Fin.last (d^2))) bits (scan _)))

#print axioms check_pass

end Andreev.ShortTour
