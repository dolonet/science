import Grid.StaticTests

/-! The compiler does not take a directory. Even the templates
for rows of a proposed search depend only on the source program. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}

variable (A : Input B d m t) (v : Fin m → Bool) (u : Sub a b m t)

def build (k : Engine) : {a b : ℕ} → State a b → Program → Script a b
  | _,_,r,.check z w => Script.inv k.reverse (Script.inv (!w) (query r z))
  | _,_,r,.both p q => .fork (!k.reverse) (build k r p) (build k r q)
  | _,_,r,.either p q => .fork k.reverse (build k r p) (build k r q)
  | _,_,r,.cells f p => .cells (select k f)
      (build k {Sub.upX.st r with x := some 0} p)
  | _,_,r,.shifts f p => pairLoop (select k f)
      (build k {twice.st r with z := some choice} p)
  | _,_,r,.chooseA p => .rows (select k .any)
      (build k {Sub.upY.st r with a := some 0} p)
  | _,_,r,.chooseB p => .rows (select k .any)
      (build k {Sub.upY.st r with b := some 0} p)
  | _,_,r,.rows f s p => pick r (select k f) s (fun w z =>
      build k {w.st r with u := z} p)
  | _,_,r,.inner f s p => pick r (select k f) s (fun w z =>
      build k {w.st r with v := z} p)
  | _,_,r,.compare _ f => .consult r f

theorem build_eq (k : Engine) (r : State a b) (p : Program) :
    expand A v u (build k r p) = Direct.gen A k (u.st r) p := by
  induction p generalizing a b r with
  | check z w => rw [build,Script.inv_eq,Script.inv_eq,query_eq,Direct.gen]
  | both _ _ g h | either _ _ g h => rw [build,expand,g,h,Direct.gen]
  | cells f p ih =>
    rw [build,expand,Direct.gen]
    congr 1
    funext j
    rw [ih]
    exact congrArg (fun s => Direct.gen A k {s with x := some j} p)
      ((Sub.map_st Sub.upX (u.bindX j) r).trans (by rw [Sub.liftX]))
  | shifts f p ih =>
    rw [build,Direct.gen]
    apply pairs_eq
    intro z
    rw [ih]
    exact congrArg (fun s => Direct.gen A k {s with z := some z} p)
      ((Sub.map_st twice (boundPair u z) r).trans (by rw [twice_eval]))
  | chooseA p ih =>
    rw [build,expand,Direct.gen]
    congr 1
    funext j
    rw [ih]
    exact congrArg (fun s => Direct.gen A k {s with a := some j} p)
      ((Sub.map_st Sub.upY (u.bindY j) r).trans (by rw [Sub.liftY]))
  | chooseB p ih =>
    rw [build,expand,Direct.gen]
    congr 1
    funext j
    rw [ih]
    exact congrArg (fun s => Direct.gen A k {s with b := some j} p)
      ((Sub.map_st Sub.upY (u.bindY j) r).trans (by rw [Sub.liftY]))
  | rows f s p ih =>
    rw [build,Direct.gen]
    apply pick_eq
    intro c e w z l hw
    rw [ih]
    exact congrArg (fun s => Direct.gen A k {s with u := l.link z} p)
      ((Sub.map_st w l r).trans (by rw [hw]))
  | inner f s p ih =>
    rw [build,Direct.gen]
    apply pick_eq
    intro c e w z l hw
    rw [ih]
    exact congrArg (fun s => Direct.gen A k {s with v := l.link z} p)
      ((Sub.map_st w l r).trans (by rw [hw]))
  | compare _ f => rw [build,expand,Direct.gen]

def empty : Sub 0 0 m t := ⟨Fin.elim0,Fin.elim0⟩
def program (k : Engine) (p : Program) : Script 0 0 :=
  build k ⟨none,none,none,none,none,none⟩ p

theorem program_eq (k : Engine) (p : Program) :
    expand A v empty (program k p) = Direct.gen A k ⟨none,none,none,none,none,none⟩ p := by
  rw [program,build_eq]; rfl

end Grid.Physical.Static
