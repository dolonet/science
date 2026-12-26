import Grid.StaticForce

/-! Compile literal, sign and assignment tests. The only assignment
operation that remains in a script is reading a single addressed bit. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}

variable (A : Input B d m t) (v : Fin m → Bool) (u : Sub a b m t)

open SignedHorn

def prem (r : State a b) (f : Family) (k : Kind) : ProbeAt a b :=
  fun w s x => match k with
  | .horn => if s then ink (w.st r) f x else .bit true
  | .dualHorn => if s then targets (w.st r) f x
    else Script.join (.flip (targets (w.st r) f x)) (ink (w.st r) f x)

theorem prem_eq (r : State a b) (f : Family) (k : Kind) (V : Direct.Vector m) :
    ProbeSpec A (Direct.cell V) u (prem r f k) (Direct.antecedent A (u.st r) f V k) := by
  intro c e w s x z hw
  cases k <;> cases s <;>
    simp only [prem,Direct.antecedent,Bool.false_eq_true,if_false,if_true]
  · rfl
  · rw [ink_eq,Sub.map_st,hw]
  · rw [Script.join_eq,expand,targets_eq,ink_eq,Sub.map_st,hw]
  · rw [targets_eq,Sub.map_st,hw]

def finalTest (r : State a b) (f : Family) (k : Kind) : ProbeAt a b :=
  fun w s x => match k with
  | .horn => Script.inv (!s) (ink (w.st r) f x)
  | .dualHorn => if s then .fork true (targets (w.st r) f x) (.flip (ink (w.st r) f x))
    else Script.join (.flip (targets (w.st r) f x)) (ink (w.st r) f x)

theorem final_eq (r : State a b) (f : Family) (k : Kind) (V : Direct.Vector m) :
    ProbeSpec A (Direct.cell V) u (finalTest r f k) (Direct.finalCheck A (u.st r) f V k) := by
  intro c e w s x z hw
  cases k
  · simp only [finalTest,Direct.finalCheck,Script.inv_eq,ink_eq,Sub.map_st,hw]
  · cases s <;> simp only [finalTest,Direct.finalCheck,Bool.false_eq_true,if_false,if_true]
    · rw [Script.join_eq,expand,targets_eq,ink_eq,Sub.map_st,hw]
    · rw [expand,expand,targets_eq,ink_eq,Sub.map_st,hw]

def excludeAt (j : Fin a) (k : Kind) : ProbeAt a b :=
  fun w s x =>
    let no := Script.flip (Script.equal (b:=_) x (point (w.x j)))
    let yes := Script.bit true
    match k with
    | .horn => if s then yes else no
    | .dualHorn => if s then no else yes

theorem exclude_eq (j : Fin a) (k : Kind) :
    ProbeSpec A v u (excludeAt j k) (Direct.exclude (u.x j) k) := by
  intro c e w s x z hw
  subst u
  cases k <;> cases s <;> rfl

def edgeLit (i : Fin a) (pos s : Bool) (x : Direct.Arg a) : Script a b :=
  .fork true (.equal x (point i)) (.bit (decide (s = pos)))

def arc (i j : Fin a) (p q : Bool) : ProbeAt a b :=
  fun w s x => Script.join (edgeLit (w.x i) p s x) (edgeLit (w.x j) q s x)

def sign (x : Direct.Cursor m) := decide (x.val%2 = 1)

theorem arc_eq (i j : Fin a) (y z : Direct.Cursor m)
    (hi : u.x i = callCell y) (hj : u.x j = callCell (callFlip z)) :
    ProbeSpec A v u (arc i j (sign y) (sign (callFlip z))) (Direct.edge y z) := by
  intro c e w s x l hw
  subst u
  change l.x (w.x i) = _ at hi
  change l.x (w.x j) = _ at hj
  simp only [arc,Script.join_eq,edgeLit,expand,Sub.map_point,hi,hj]
  rfl

end Grid.Physical.Static
