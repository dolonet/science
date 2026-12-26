import Grid.StaticClause

/-! The two implication tests use the same clause visitor. For a
forced literal the visitor compares two vector conditions. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}

variable (A : Input B d m t) (v : Fin m → Bool) (u : Sub a b m t)

def forcing (r : State a b) (f : Family) (p q : ProbeAt a b) : Script a b :=
  .flip (.fork true
    (localField r.u .pos fun x => .flip (.fork true (p Sub.upX false x)
      (.flip (q Sub.upX false x))))
    (.fork true
      (localField r.u .neg fun x => .flip (.fork true (p Sub.upX true x)
        (.flip (q Sub.upX true x))))
      (visitR r f.source fun w l =>
        .flip (.fork true (constraint r f p w l) (.flip (constraint r f q w l))))))

theorem force_eq (r : State a b) (f : Family) (p q : ProbeAt a b)
    (i j : Direct.Probe B m t) (H : ProbeSpec A v u p i) (K : ProbeSpec A v u q j) :
    expand A v u (forcing r f p q) = Direct.force A (u.st r) f i j := by
  rw [forcing,expand,expand,Direct.force]
  congr 2
  · apply localField_eq
    intro k x
    rw [expand,expand,expand,H _ _ _ _ (Sub.liftX _ _),K _ _ _ _ (Sub.liftX _ _)]
  rw [expand]
  congr 1
  · apply localField_eq
    intro k x
    rw [expand,expand,expand,H _ _ _ _ (Sub.liftX _ _),K _ _ _ _ (Sub.liftX _ _)]
  apply visitR_eq
  intro c e w l z hw
  rw [expand,expand,expand,constraint_eq A v u r f p i H w l z hw,
    constraint_eq A v u r f q j K w l z hw]

def chooseLit (r : State a b) (f : Family) (p : ProbeAt a b) : Script a b :=
  .flip (cleanRows r f fun w s x =>
    if s then .fork true (targets (w.st r) f x) (p w s x)
    else Script.join (.flip (targets (w.st r) f x)) (p w s x))

theorem choose_eq (r : State a b) (f : Family) (p : ProbeAt a b)
    (q : Direct.Probe B m t) (H : ProbeSpec A v u p q) :
    expand A v u (chooseLit r f p) = Direct.choose A (u.st r) f q := by
  rw [chooseLit,expand,Direct.choose]
  congr 1
  apply clean_eq
  intro c e w s x z hw
  cases s
  · simp only [Bool.false_eq_true,if_false]
    rw [Script.join_eq,expand,targets_eq,Sub.map_st,hw,H _ _ _ _ hw]
  · simp only [if_true]
    rw [expand,targets_eq,Sub.map_st,hw,H _ _ _ _ hw]

end Grid.Physical.Static
