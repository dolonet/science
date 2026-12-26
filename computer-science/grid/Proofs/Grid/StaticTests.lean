import Grid.StaticMasks

/-! Compile each atomic geometric test to instructions over names. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}

variable (A : Input B d m t) (v : Fin m → Bool) (u : Sub a b m t)

def inside (r : State a b) (U V : Mask) :=
  visitM r U (fun w x => member (w.st r) x V)

theorem inside_eq (r : State a b) (U V : Mask) :
    expand A v u (inside r U V) = Direct.sub A (u.st r) U V := by
  rw [inside,Direct.sub]
  apply visitM_eq
  intro c w x z hw
  rw [member_eq,Sub.map_st,hw]

def query (r : State a b) : Test → Script a b
  | .yes => .bit true
  | .member U f => member r (askPoint r f) U
  | .subset U V => inside r U V
  | .apart U V => visitM r U (fun w x => .flip (member (w.st r) x V))
  | .nonempty U => .flip (visitM r U fun _ _ => .bit false)
  | .narrow k => visitR r .proposed (fun _ z => .narrow z k)
  | .equal U V => .fork true (inside r U V) (inside r V U)

theorem query_eq (r : State a b) (s : Test) :
    expand A v u (query r s) = Direct.ask A (u.st r) s := by
  cases s with
  | yes => rfl
  | member U f => rw [query,member_eq,Sub.map_point_arg,Direct.ask]
  | subset U V => rw [query,inside_eq,Direct.ask]
  | apart U V =>
    rw [query,Direct.ask]
    apply visitM_eq
    intro c w x z hw
    rw [expand,member_eq,Sub.map_st,hw]
  | nonempty U =>
    rw [query,expand,Direct.ask]
    congr 1
    apply visitM_eq
    intro _ _ _ _ _
    rfl
  | narrow k =>
    rw [query,Direct.ask]
    apply visitR_eq
    intro _ _ _ _ _ _
    rfl
  | equal U V => rw [query,expand,inside_eq,inside_eq,Direct.ask]

end Grid.Physical.Static
