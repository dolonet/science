import Grid.StaticRows

/-! A continuation may be instantiated either with a term name
or with a pair of cells naming a shift. Both instantiations use
one fixed expression per branch. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}

variable (A : Input B d m t) (v : Fin m → Bool) (u : Sub a b m t)

abbrev RowCont (a b : ℕ) :=
  {c e : ℕ} → Sub a b c e → Link c e → Script c e

def RowSpec (p : RowCont a b) (q : Link m t → Code B m t) :=
  ∀ {c e : ℕ} (w : Sub a b c e) (l : Link c e) (z : Sub c e m t),
    w.thenS z = u → expand A v z (p w l) = q (z.link l)

def address (r : State a b) : Link (a+2) b :=
  some (.inr (r.a,r.b,choice))

@[simp] theorem address_eq (r : State a b) (z : Pair m) :
    (boundPair u z).link (address r) = some (.inr ((u.st r).a,(u.st r).b,z)) := by rfl

def visitR (r : State a b) (s : Source) (p : RowCont a b) : Script a b :=
  match s with
  | .input => .rows .all (p Sub.upY (some (.inl 0)))
  | .proposed => pairLoop .all
    (Script.join (.flip (checkShift (twice.st r) choice)) (p twice (address r)))

theorem visitR_eq (r : State a b) (s : Source) (p : RowCont a b)
    (q : Link m t → Code B m t) (H : RowSpec A v u p q) :
    expand A v u (visitR r s p) = Direct.visitRows A (u.st r) s q := by
  cases s with
  | input =>
    rw [visitR,expand,Direct.visitRows]
    congr 1
    funext j
    exact H Sub.upY (some (.inl 0)) (u.bindY j) (Sub.liftY _ _)
  | proposed =>
    rw [visitR]
    refine pairs_eq A v u .all _ (fun z =>
      Direct.join (.flip (Direct.shifts A (u.st r) z))
        (q (some (.inr ((u.st r).a,(u.st r).b,z))))) ?_
    intro z
    rw [Script.join_eq,expand,shift_eq,Sub.map_st,twice_eval,choice_eval,
      H twice _ _ (twice_eval _ _),address_eq]

def pick (r : State a b) (f : Fold) (s : Source) (p : RowCont a b) : Script a b :=
  match s with
  | .input => .rows f (p Sub.upY (some (.inl 0)))
  | .proposed => pairLoop f (.fork (!ReaderStep.every f)
    (Script.inv (ReaderStep.every f) (checkShift (twice.st r) choice)) (p twice (address r)))

theorem pick_eq (r : State a b) (f : Fold) (s : Source) (p : RowCont a b)
    (q : Link m t → Code B m t) (H : RowSpec A v u p q) :
    expand A v u (pick r f s p) = Direct.selectRow A (u.st r) f s q := by
  cases s with
  | input =>
    rw [pick,expand,Direct.selectRow]
    congr 1
    funext j
    exact H Sub.upY (some (.inl 0)) (u.bindY j) (Sub.liftY _ _)
  | proposed =>
    rw [pick,Direct.selectRow]
    apply pairs_eq
    intro z
    rw [expand,Script.inv_eq,shift_eq,Sub.map_st,twice_eval,choice_eval,
      H twice _ _ (twice_eval _ _),address_eq]

end Grid.Physical.Static
