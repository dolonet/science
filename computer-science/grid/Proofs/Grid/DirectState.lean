import Grid.DirectInput

/-! Address registers after erasing all proofs about terms
and positions. No register contains a point or an input list. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

abbrev Pair (m : ℕ) := Fin m × Fin m
abbrev Link (m t : ℕ) := Option (Sum (Fin t) (Option (Fin t) × Option (Fin t) × Pair m))

structure State (m t : ℕ) where
  a : Option (Fin t)
  b : Option (Fin t)
  u : Link m t
  v : Link m t
  x : Option (Fin m)
  z : Option (Pair m)

def eraseRow : Wire.Link X l → Link X.card l.length
  | none => none
  | some (.inl i) => some (.inl i.val)
  | some (.inr (a,b,z)) => some (.inr (a.map Subtype.val,b.map Subtype.val,z))

def erase (r : Wire.State X l) : State X.card l.length :=
  ⟨r.a.map Subtype.val,r.b.map Subtype.val,eraseRow r.t,eraseRow r.u,r.x,r.z⟩

def rowAt (r : State m t) : Slot → Link m t
  | .a => r.a.map Sum.inl
  | .b => r.b.map Sum.inl
  | .t => r.u
  | .u => r.v

def origin (z : Link m t) (s : Side) : Option (Fin t) :=
  match z with
  | none => none
  | some (.inl i) => some i
  | some (.inr (a,b,_)) => match s with | .pos => a | .neg => b

theorem rowAt_eq (r : Wire.State X l) (a : Slot) :
    rowAt (erase r) a = eraseRow (Wire.get r a) := by
  cases a <;> simp only [erase,Wire.get,rowAt]
  · cases r.a <;> rfl
  · cases r.b <;> rfl

theorem origin_eq (z : Wire.Link X l) (s : Side) :
    origin (eraseRow z) s = (Wire.originAt z s).map Subtype.val := by
  rcases z with _|⟨a|⟨a,b,c⟩⟩ <;> cases s <;> rfl

abbrev Arg (m : ℕ) := List (SignedRow m)
def point (i : Fin m) : Arg m := [⟨i,false⟩]
def delta (z : Pair m) : Arg m := [⟨z.1,false⟩,⟨z.2,true⟩]
def extra : Link m t → Arg m
  | some (.inr (_,_,z)) => delta z
  | _ => []
def dir (r : State m t) (f : Bool) : Arg m :=
  let v := (r.z.map delta).getD []
  if f then v else v.map SignedRow.flip
def askPoint (r : State m t) (f : Bool) :=
  let a := (r.x.map point).getD []
  if f then a ++ dir r true else a

theorem extra_eq (z : Wire.Link X l) :
    extra (eraseRow z) = (Wire.extra z).val := by
  rcases z with _|⟨a|⟨a,b,c⟩⟩ <;> rfl

theorem dir_eq (r : Wire.State X l) (f : Bool) :
    dir (erase r) f = (Wire.dir r f).val := by
  cases f <;> simp only [dir,erase,Wire.dir,Wire.displacement] <;> cases r.z <;> rfl

theorem askPoint_eq (r : Wire.State X l) (f : Bool) :
    askPoint (erase r) f = (Wire.askPoint r f).val := by
  cases f <;> simp only [askPoint,erase,Wire.askPoint,Wire.point,dir,Wire.displacement] <;>
    cases r.x <;> cases r.z <;> rfl

inductive Op (m t : ℕ) where
  | bit (x : Bool)
  | equal (a c : Arg m)
  | check (r : State m t) (f : Family)

def token : Dispatch.Op X l → Op X.card l.length
  | .bit x => .bit x
  | .equal a c => .equal a c
  | .check r f => .check (erase r) f

abbrev Code (B m t : ℕ) := Tree (Op m t) B

end Grid.Physical.Direct
