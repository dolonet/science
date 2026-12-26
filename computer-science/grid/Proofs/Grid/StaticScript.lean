import Grid.StaticScope

/-! First-order instructions. The two indices count the available
cell and term registers. Loop bodies are single subexpressions,
including the bodies of loops over variable length sign fields.
No input size, proof about the input or function-valued continuation
is stored in the program. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}

inductive Script : ℕ → ℕ → Type where
  | bit {a b} (v : Bool) : Script a b
  | equal {a b} (s z : Direct.Arg a) : Script a b
  | narrow {a b} (u : Link a b) (k : Signed.Case) : Script a b
  | consult {a b} (s : State a b) (f : Family) : Script a b
  | peek {a b} (i : Fin a) : Script a b
  | flip {a b} (q : Script a b) : Script a b
  | fork {a b} (both : Bool) (p q : Script a b) : Script a b
  | cells {a b} (f : Fold) (q : Script (a+1) b) : Script a b
  | rows {a b} (f : Fold) (q : Script a (b+1)) : Script a b
  | refs {a b} (z : Option (Fin b)) (s : Side) (q : Script (a+1) b) : Script a b

variable (A : Input B d m t) (v : Fin m → Bool)

def expand : {a b : ℕ} → Sub a b m t → Script a b → Code B m t
  | _,_,_,.bit x => .leaf (.bit x)
  | _,_,u,.equal y z => .leaf (.equal (u.arg y) (u.arg z))
  | _,_,u,.narrow z k => .leaf (.bit (narrow A (u.link z) k))
  | _,_,u,.consult s f => .leaf (.check (u.st s) f)
  | _,_,u,.peek i => .leaf (.bit (v (u.x i)))
  | _,_,u,.flip p => .flip (expand u p)
  | _,_,u,.fork f p q => .fork f (expand u p) (expand u q)
  | _,_,u,.cells f q => .many f A.cells fun j => expand (u.bindX j) q
  | _,_,u,.rows f q => Direct.raw A f fun j => expand (u.bindY j) q
  | _,_,u,.refs z s q =>
    let r := z.map u.y
    .many .all (A.bound r s) fun j => expand (u.bindX (A.addr r s j)) q

namespace Script

def join (p q : Script a b) : Script a b := .flip (.fork true (.flip p) (.flip q))
def inv (f : Bool) (q : Script a b) := if f then q.flip else q

variable (u : Sub a b m t)
theorem join_eq (p q : Script a b) :
    expand A v u (join p q) = Direct.join (expand A v u p) (expand A v u q) := by
  simp only [join,expand]; rfl

theorem inv_eq (f : Bool) (q : Script a b) :
    expand A v u (inv f q) = Direct.inv f (expand A v u q) := by
  cases f <;> simp [inv,expand,Direct.inv]

end Script

theorem bind_x (u : Sub a b m t) (i : Fin m) : (u.bindX i).x 0 = i := rfl
theorem bind_y (u : Sub a b m t) (i : Fin t) : (u.bindY i).y 0 = i := rfl

def localField (z : Link a b) (s : Side) (p : Direct.Arg (a+1) → Script (a+1) b) : Script a b :=
  .refs (origin z s) s (p (point 0 ++ (Sub.upX (b:=b)).arg (extra z)))

theorem localField_eq (u : Sub a b m t) (z : Link a b) (s : Side)
    (p : Direct.Arg (a+1) → Script (a+1) b) (q : Direct.Arg m → Code B m t)
    (H : ∀ i x, expand A v (u.bindX i) (p x) = q ((u.bindX i).arg x)) :
    expand A v u (localField z s p) = field A (u.link z) s q := by
  simp only [localField,expand,Sub.map_origin,field,H,Sub.map_append,Sub.map_point,bind_x,
    Sub.map_arg,Sub.liftX,Sub.map_extra,Sub.map_link]
  rw [Sub.map_origin]

end Grid.Physical.Static
