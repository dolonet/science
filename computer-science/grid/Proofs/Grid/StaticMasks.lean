import Grid.StaticSelect

/-! Mask tests use only fixed finite signed lists of register names.
A shift changes those lists in the compiler. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}

variable (A : Input B d m t) (v : Fin m → Bool) (u : Sub a b m t)

def member (r : State a b) (x : Direct.Arg a) : Mask → Script a b
  | .window => .flip (.cells .all (.flip (.equal ((Sub.upX (b:=b)).arg x) (point 0))))
  | .field i s => .flip (localField (rowAt r i) s fun y =>
    .flip (.equal ((Sub.upX (b:=b)).arg x) y))
  | .union U V => Script.join (member r x U) (member r x V)
  | .inter U V => .fork true (member r x U) (member r x V)
  | .minus U V => .fork true (member r x U) (.flip (member r x V))
  | .move U f => member r (x ++ (dir r f).map SignedRow.flip) U

theorem member_eq (r : State a b) (x : Direct.Arg a) (U : Mask) :
    expand A v u (member r x U) = Direct.test A (u.st r) (u.arg x) U := by
  induction U generalizing x with
  | window =>
    rw [member,expand,expand,Direct.test,Direct.window]
    congr 2
    funext j
    rw [expand,expand,Sub.map_arg,Sub.liftX,Sub.map_point,bind_x]
  | field i s =>
    rw [member,expand,Direct.test,← Sub.map_get]
    congr 1
    apply localField_eq
    intro i y
    rw [expand,expand,Sub.map_arg,Sub.liftX]
  | union U V h k => rw [member,Script.join_eq,h,k,Direct.test]
  | inter U V h k => rw [member,expand,h,k,Direct.test]
  | minus U V h k => rw [member,expand,h,expand,k,Direct.test]
  | move U f h => rw [member,h,Sub.map_append,Sub.map_flip,Sub.map_dir,Direct.test]

abbrev Each (a b : ℕ) := {c : ℕ} → Sub a b c b → Direct.Arg c → Script c b

def EachSpec (p : Each a b) (q : Direct.Arg m → Code B m t) :=
  ∀ {c : ℕ} (w : Sub a b c b) (x : Direct.Arg c) (z : Sub c b m t),
    w.thenS z = u → expand A v z (p w x) = q (z.arg x)

def visitM (r : State a b) : Mask → Each a b → Script a b
  | .window,p => .cells .all (p Sub.upX (point 0))
  | .field j s,p => localField (rowAt r j) s (p Sub.upX)
  | .union U V,p => .fork true (visitM r U p) (visitM r V p)
  | .inter U V,p => visitM r U fun w x => Script.join (.flip (member (w.st r) x V)) (p w x)
  | .minus U V,p => visitM r U fun w x => Script.join (member (w.st r) x V) (p w x)
  | .move U f,p => visitM r U fun w x => p w (x ++ dir (w.st r) f)

theorem visitM_eq (r : State a b) (U : Mask) (p : Each a b)
    (q : Direct.Arg m → Code B m t) (H : EachSpec A v u p q) :
    expand A v u (visitM r U p) = Direct.visit A (u.st r) U q := by
  induction U generalizing p q with
  | window =>
    rw [visitM,expand,Direct.visit,Direct.window]
    congr 1
    funext j
    exact H Sub.upX (point 0) (u.bindX j) (Sub.liftX _ _)
  | field j s =>
    rw [visitM,Direct.visit,← Sub.map_get]
    apply localField_eq
    exact fun i x => H Sub.upX x _ (Sub.liftX _ _)
  | union U V h k => rw [visitM,expand,h p q H,k p q H,Direct.visit]
  | inter U V h _ =>
    rw [visitM,Direct.visit]
    apply h
    intro c w x z hw
    rw [Script.join_eq,expand,member_eq,Sub.map_st,hw,H w x z hw]
  | minus U V h _ =>
    rw [visitM,Direct.visit]
    apply h
    intro c w x z hw
    rw [Script.join_eq,member_eq,Sub.map_st,hw,H w x z hw]
  | move U f h =>
    rw [visitM,Direct.visit]
    apply h
    intro c w x z hw
    rw [H w _ z hw,Sub.map_append,Sub.map_dir,Sub.map_st,hw]

end Grid.Physical.Static
