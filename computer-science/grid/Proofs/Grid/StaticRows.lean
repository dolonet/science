import Grid.StaticScript

/-! Binding one or two cell registers and one term register.
Reconstructing proposed rows does not materialize a row list. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}

variable (A : Input B d m t) (v : Fin m → Bool) (u : Sub a b m t)


def matchOne (z w : Link a b) (s : Side) : Script a b :=
  localField z s fun x => .flip (localField (Sub.upX.link w) s fun y =>
    .flip (.equal ((Sub.upX (b:=b)).arg x) y))

theorem match_eq (z w : Link a b) (s : Side) :
    expand A v u (matchOne z w s) = matchAt A (u.link z) (u.link w) s := by
  unfold matchOne matchAt
  apply localField_eq
  intro i x
  rw [expand]
  have hw : u.link w = (u.bindX i).link (Sub.upX.link w) := by
    rw [Sub.map_link,Sub.liftX]
  rw [hw]
  congr 1
  apply localField_eq
  intro j y
  rw [expand,expand,Sub.map_arg,Sub.liftX]

def project (z : Link a b) (s : Side) : Script a b :=
  let w : Link a (b+1) := some (.inl 0)
  let r := Sub.upY.link z
  .flip (.rows .all (.flip (.fork true (matchOne r w s) (matchOne w r s))))

theorem project_eq (z : Link a b) (s : Side) :
    expand A v u (project z s) = Direct.projected A (u.link z) s := by
  rw [project,expand,expand,Direct.projected]
  congr 2
  funext i
  rw [expand,expand,match_eq,match_eq,Sub.map_link,Sub.liftY]
  rfl

def checkShift (r : State a b) (z : Pair a) : Script a b :=
  let w : Link a b := some (.inr (r.a,r.b,z))
  .fork true (project w .pos) (project w .neg)

theorem shift_eq (r : State a b) (z : Pair a) :
    expand A v u (checkShift r z) = Direct.shifts A (u.st r) (u.pair z) := by
  rw [checkShift,expand,project_eq,project_eq]
  rfl

def twice : Sub a b (a+2) b := Sub.upX.thenS Sub.upX
def choice : Pair (a+2) := (Fin.succ 0,0)

def boundPair (u : Sub a b m t) (z : Pair m) := (u.bindX z.1).bindX z.2
@[simp] theorem twice_eval (z : Pair m) : twice.thenS (boundPair u z) = u := by
  change Sub.upX.thenS (Sub.upX.thenS ((u.bindX z.1).bindX z.2)) = _
  rw [Sub.liftX,Sub.liftX]
@[simp] theorem choice_eval (z : Pair m) : (boundPair u z).pair choice = z := by
  rfl

def pairLoop (f : Fold) (p : Script (a+2) b) : Script a b := .cells f (.cells f p)

theorem pairs_eq (f : Fold) (p : Script (a+2) b) (q : Pair m → Code B m t)
    (H : ∀ z, expand A v (boundPair u z) p = q z) :
    expand A v u (pairLoop f p) = Direct.pairs A f q := by
  rw [pairLoop,expand,Direct.pairs]
  congr 1
  funext i
  rw [expand]
  congr 1
  exact funext fun j => H (i,j)

end Grid.Physical.Static
