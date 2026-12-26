import Grid.DirectRow

/-! Two finite sorts of names, for cell and term registers. Renaming
is shared between the compiler and the interpretation of free names. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}

structure Sub (a b c e : ℕ) where
  x : Fin a → Fin c
  y : Fin b → Fin e

namespace Sub

def id : Sub a b a b := ⟨fun i => i,fun i => i⟩
def thenS (u : Sub a b c e) (v : Sub c e g h) : Sub a b g h :=
  ⟨fun i => v.x (u.x i),fun j => v.y (u.y j)⟩

def upX : Sub a b (a+1) b := ⟨Fin.succ,fun i => i⟩
def upY : Sub a b a (b+1) := ⟨fun i => i,Fin.succ⟩

def bindX (u : Sub a b c e) (x : Fin c) : Sub (a+1) b c e :=
  ⟨Fin.cases x u.x,u.y⟩
def bindY (u : Sub a b c e) (y : Fin e) : Sub a (b+1) c e :=
  ⟨u.x,Fin.cases y u.y⟩

@[simp] theorem liftX (u : Sub a b c e) (x : Fin c) : upX.thenS (u.bindX x) = u := by
  have he : (fun i => (u.bindX x).x i.succ) = u.x := by funext i; simp [bindX]
  exact congrArg (fun z => Sub.mk z u.y) he
@[simp] theorem liftY (u : Sub a b c e) (y : Fin e) : upY.thenS (u.bindY y) = u := by
  have he : (fun i => (u.bindY y).y i.succ) = u.y := by funext i; simp [bindY]
  exact congrArg (fun z => Sub.mk u.x z) he

variable (u : Sub a b c e) (v : Sub c e g h)

def row (x : SignedRow a) : SignedRow c := ⟨u.x x.row,x.negative⟩
def arg (z : Direct.Arg a) : Direct.Arg c := z.map u.row
def pair (z : Pair a) : Pair c := (u.x z.1,u.x z.2)
def link (r : Link a b) : Link c e :=
  match r with
  | none => none
  | some (.inl i) => some (.inl (u.y i))
  | some (.inr (i,j,z)) => some (.inr (i.map u.y,j.map u.y,u.pair z))
def st (s : State a b) : State c e :=
  ⟨s.a.map u.y,s.b.map u.y,u.link s.u,u.link s.v,s.x.map u.x,s.z.map u.pair⟩

@[simp] theorem map_arg (z : Direct.Arg a) : v.arg (u.arg z) = (u.thenS v).arg z := by
  rw [arg,arg,List.map_map]; rfl
@[simp] theorem map_pair (z : Pair a) : v.pair (u.pair z) = (u.thenS v).pair z := rfl
@[simp] theorem map_link (z : Link a b) : v.link (u.link z) = (u.thenS v).link z := by
  rcases z with _|⟨j|⟨i,j,z⟩⟩ <;> simp only [link,Option.map_map,map_pair] <;> rfl
@[simp] theorem map_st (s : State a b) : v.st (u.st s) = (u.thenS v).st s := by
  simp only [st,Option.map_map,map_link]
  rfl

@[simp] theorem map_origin (z : Link a b) (s : Side) :
    (origin z s).map u.y = origin (u.link z) s := by
  rcases z with _|⟨j|⟨i,j,z⟩⟩ <;> cases s <;> rfl
@[simp] theorem map_extra (z : Link a b) : u.arg (extra z) = extra (u.link z) := by
  rcases z with _|⟨j|⟨i,j,z⟩⟩ <;> rfl
@[simp] theorem map_point (i : Fin a) : u.arg (point i) = point (u.x i) := rfl
@[simp] theorem map_append (s z : Direct.Arg a) : u.arg (s ++ z) = u.arg s ++ u.arg z :=
  List.map_append ..
@[simp] theorem map_flip (z : Direct.Arg a) :
    u.arg (z.map SignedRow.flip) = (u.arg z).map SignedRow.flip := by
  simp only [arg,List.map_map]; rfl
@[simp] theorem map_dir (r : State a b) (f : Bool) : u.arg (dir r f) = dir (u.st r) f := by
  cases f <;> simp only [dir,st,map_flip] <;> cases r.z <;> rfl
@[simp] theorem map_point_arg (r : State a b) (f : Bool) :
    u.arg (askPoint r f) = askPoint (u.st r) f := by
  cases f <;> simp only [askPoint,if_true,map_append,map_dir]
  · change u.arg _ = _
    simp only [st]; cases r.x <;> rfl
  · congr 1; simp only [st]; cases r.x <;> rfl
@[simp] theorem map_get (r : State a b) (s : Slot) : u.link (rowAt r s) = rowAt (u.st r) s := by
  cases s <;> simp only [rowAt,st]
  · cases r.a <;> rfl
  · cases r.b <;> rfl

end Sub
end Grid.Physical.Static
