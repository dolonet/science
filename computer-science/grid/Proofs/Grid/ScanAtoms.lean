import Grid.ScanDistinct

/-! All non-comparison leaves of the six programs on raw lists. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

def within (d : Tape X l) (r : Reg X l) (A C : Mask) :=
  A.every d r (fun x => C.probe d r x)

theorem within_hit (d : Tape X l) (r : Reg X l) (A C : Mask) :
    within d r A C = true ↔ A.eval r.frame.decode ⊆ C.eval r.frame.decode := by
  simp only [within,every_hit,probe_hit,Finset.subset_iff]

def atom (d : Tape X l) (r : Reg X l) : Test → Bool
  | .yes => true
  | .member A f => A.probe d r (if f then r.xval + r.zval else r.xval)
  | .subset A C => within d r A C
  | .apart A C => A.every d r (fun x => !C.probe d r x)
  | .nonempty A => !A.every d r (fun _ => false)
  | .narrow k => narrowAll d r k
  | .equal A C => within d r A C && within d r C A

theorem atom_eval (d : Tape X l) (r : Reg X l) (t : Test) :
    atom d r t = true ↔ t.eval r.frame.decode := by
  cases t with
  | yes => simp [atom,Test.eval]
  | member _ _ => exact probe_hit d r _ _
  | subset _ _ => exact within_hit ..
  | apart A C => simp only [Test.eval,atom,every_hit,bnot_true,probe_hit,disjoint_left]
  | nonempty A => rw [atom,bnot_true,every_hit]; simp [Test.eval,Finset.Nonempty]
  | narrow k => exact narrow_all d r k
  | equal A C =>
    rw [atom,Bool.and_eq_true,within_hit,within_hit,Test.eval]
    exact ⟨fun h => Subset.antisymm h.1 h.2,fun e => ⟨e.le,e.ge⟩⟩

theorem atom_scan (d : Tape X l) (r : Reg X l) (t : Test) :
    atom d r t = true ↔ t.scan r.frame :=
  (atom_eval d r t).trans (scan_iff (raw_correct d.listing).1 _ _).symm

end Grid.Scan
