import Grid.StaticProbe

/-! A fixed family of local scripts for each call site. The selector
has finite range. A job contributes at most two new cell registers
and a read-only vector port. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}

variable (A : Input B d m t) (v : Fin m → Bool) (u : Sub a b m t)

open SignedHorn

inductive Tag
  | active
  | edge (s t : Bool)
  | empty
  | update (k : Kind)
  | final (k : Kind)
  | image

abbrev Tag.extra : Tag → ℕ
  | .edge _ _ => 2
  | .active | .update _ => 1
  | _ => 0

def tag : Direct.Job m → Tag
  | .active _ => .active
  | .edge i j => .edge (sign i) (sign (callFlip j))
  | .empty => .empty
  | .propagate k _ _ => .update k
  | .final k _ => .final k
  | .image _ => .image

def port : Direct.Job m → Fin m → Bool
  | .propagate _ w _ | .final _ w => Direct.cell w
  | .image s => fun j => (s.get? j.val).getD false
  | _ => fun _ => false

def bind : (j : Direct.Job m) → Sub (a+(tag j).extra) b m t
  | .active j | .propagate _ _ j => u.bindX j
  | .edge i j => boundPair u (callCell i,callCell j)
  | .empty | .final _ _ | .image _ => u

def subroutine (r : State a b) (f : Family) : (j : Tag) → Script (a+j.extra) b
  | .active => targets (Sub.upX.st r) f (point 0)
  | .edge s t =>
    let w := twice.st r
    .fork true (targets w f (point (Fin.succ 0)))
      (.fork true (targets w f (point 0))
        (chooseLit w f (arc (Fin.succ 0) 0 s t)))
  | .empty => chooseLit r f (fun _ _ _ => .bit false)
  | .update k =>
    let w := Sub.upX.st r
    .fork true (targets w f (point 0))
      (Script.join (.peek 0) (forcing w f (prem w f k) (excludeAt 0 k)))
  | .final k => cleanRows r f (finalTest r f k)
  | .image => cleanRows r f (fun w s x => Script.inv (!s) (ink (w.st r) f x))

theorem flipped (j : Direct.Cursor m) : callCell j = callCell (callFlip j) := by
  apply Fin.ext
  change (callCell j).val = (2*(callCell j).val + _)/2
  cases decide (j.val%2 = 1) <;> simp only [Bool.not_false,Bool.not_true,
    Bool.toNat_true,Bool.toNat_false] <;> omega

theorem local_eq (r : State a b) (f : Family) (j : Direct.Job m) :
    expand A (port j) (bind u j) (subroutine r f (tag j)) =
      Direct.command A (u.st r) f j := by
  cases j with
  | active j =>
    simp only [port,tag,bind,subroutine,Direct.command,Direct.active,targets_eq,
      Sub.map_st,Sub.liftX,Sub.map_point,bind_x]
  | edge i j =>
    simp only [port,tag,bind,subroutine,Direct.command,Direct.active]
    rw [expand,expand,targets_eq,targets_eq,Sub.map_st,twice_eval,
      Sub.map_point,Sub.map_point]
    congr 2
    rw [choose_eq _ _ _ _ _ _ _ (arc_eq A (fun _ => false) (boundPair u (callCell i,callCell j)) (Fin.succ 0) 0 i j rfl (flipped j)),
      Sub.map_st,twice_eval]
  | empty =>
    simp only [port,tag,bind,subroutine,Direct.command]
    apply choose_eq
    intro _ _ _ _ _ _ _
    rfl
  | propagate k V j =>
    simp only [port,tag,bind,subroutine,Direct.command,Direct.active]
    rw [expand,targets_eq,Script.join_eq,expand,Sub.map_point,bind_x,Sub.map_st,Sub.liftX]
    rw [force_eq _ _ _ _ _ _ _ _ _ (prem_eq _ _ _ _ _ _) (exclude_eq _ _ _ _ _),
      Sub.map_st,Sub.liftX]
    rfl
  | final k V =>
    simp only [port,tag,bind,subroutine,Direct.command]
    exact clean_eq A _ u _ _ _ _ (final_eq _ _ _ _ _ _)
  | image s =>
    simp only [port,tag,bind,subroutine,Direct.command]
    apply clean_eq
    intro c e w s x z hw
    rw [Script.inv_eq,ink_eq,Sub.map_st,hw]

end Grid.Physical.Static
