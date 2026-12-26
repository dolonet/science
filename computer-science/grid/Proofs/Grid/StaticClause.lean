import Grid.StaticCompiler

/-! Local clause tests on the same scoped instruction set.
The variables of a clause are traversed without copying it. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}

variable (A : Input B d m t) (v : Fin m → Bool) (u : Sub a b m t)

abbrev ProbeAt (a b : ℕ) :=
  {c e : ℕ} → Sub a b c e → Bool → Direct.Arg c → Script c e

def ProbeSpec (p : ProbeAt a b) (q : Direct.Probe B m t) :=
  ∀ {c e : ℕ} (w : Sub a b c e) (s : Bool) (x : Direct.Arg c) (z : Sub c e m t),
    w.thenS z = u → expand A v z (p w s x) = q s (z.arg x)

def targets (r : State a b) (f : Family) (x : Direct.Arg a) :=
  match f with
  | .translated => member r x (.inter .window (.move .window false))
  | _ => member r x .window

theorem targets_eq (r : State a b) (f : Family) (x : Direct.Arg a) :
    expand A v u (targets r f x) = Direct.live A (u.st r) f (u.arg x) := by
  cases f <;> rw [targets,member_eq,Direct.live]

theorem adjust_eq (r : State a b) (f : Family) :
    u.arg (adjust r f) = adjust (u.st r) f := by
  cases f <;> simp only [adjust,Sub.map_dir] <;> rfl

def ink (r : State a b) (f : Family) (x : Direct.Arg a) : Script a b :=
  .fork true (targets r f x) (.flip (.cells .all
    (.flip (.fork true (.equal ((Sub.upX (b:=b)).arg x) (point 0)) (.peek 0)))))

theorem ink_eq (r : State a b) (f : Family) (x : Direct.Arg a) :
    expand A v u (ink r f x) = Direct.color A (u.st r) f v (u.arg x) := by
  rw [ink,expand,targets_eq,expand,expand,Direct.color]
  congr 3
  funext j
  rw [expand,expand,expand,expand,Sub.map_arg,Sub.liftX,Sub.map_point,bind_x]

def constraint (r : State a b) (f : Family) (p : ProbeAt a b) (w : Sub a b c e)
    (l : Link c e) : Script c e :=
  .fork true (localField l .pos (fun x =>
    p (w.thenS Sub.upX) true (x ++ adjust ((w.thenS Sub.upX).st r) f)))
    (localField l .neg (fun x =>
    p (w.thenS Sub.upX) false (x ++ adjust ((w.thenS Sub.upX).st r) f)))

theorem constraint_eq (r : State a b) (f : Family) (p : ProbeAt a b)
    (q : Direct.Probe B m t) (H : ProbeSpec A v u p q) :
    RowSpec A v u (fun w l => constraint r f p w l) (Direct.clause A (u.st r) f q) := by
  intro c e w l z hw
  change expand A v z (constraint r f p w l) = _
  rw [constraint,expand,Direct.clause]
  have hw' (j : Fin m) : (w.thenS Sub.upX).thenS (z.bindX j) = u := by
    change w.thenS (Sub.upX.thenS (z.bindX j)) = u
    rw [Sub.liftX,hw]
  congr 1 <;> apply localField_eq <;> intro i x <;>
    rw [H _ _ _ _ (hw' i),Sub.map_append,adjust_eq,Sub.map_st,hw']

def cleanRows (r : State a b) (f : Family) (p : ProbeAt a b) : Script a b :=
  .fork true (localField r.u .pos (fun x => .flip (p Sub.upX false x)))
    (.fork true (localField r.u .neg (fun x => .flip (p Sub.upX true x)))
      (visitR r f.source (fun w l => .flip (constraint r f p w l))))

theorem clean_eq (r : State a b) (f : Family) (p : ProbeAt a b)
    (q : Direct.Probe B m t) (H : ProbeSpec A v u p q) :
    expand A v u (cleanRows r f p) = Direct.clean A (u.st r) f q := by
  rw [cleanRows,expand,Direct.clean]
  congr 1
  · apply localField_eq
    intro i x
    rw [expand,H _ _ _ _ (Sub.liftX _ _)]
  rw [expand]
  congr 1
  · apply localField_eq
    intro i x
    rw [expand,H _ _ _ _ (Sub.liftX _ _)]
  apply visitR_eq
  intro c e w l z hw
  rw [expand,constraint_eq A v u r f p q H w l z hw]

end Grid.Physical.Static
