import Grid.WireCount

/-! Addressed field and row loops. A row is used only after its two
sign lists pass the conflict test. -/
namespace Grid.Physical.Wire
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}

def field (P : Port F) (u : Link X l) (s : Side)
    (p : Arg X 3 → Plan X B i) : Plan X B (i+1) :=
  each P (originAt u s) s (fun j => p ((cellArg j).add (extra u)))

theorem field_eq (P : Port F) (u : Link X l) (s : Side) (p : Arg X 3 → Plan X B i) :
    field P u s p = scanField F (view D u) s p := by
  rw [field,each_eq,origin_eq D,extra_eq D]; rfl

def rawScan (P : Port F) (p : RawIndex l → Plan X B i) : Plan X B (i+2) :=
  .all D.listing.terms (fun t =>
    if h : validTerm P t = true then
      .lift (Nat.le_succ _) (p ⟨t,(keep_eq F t).symm.trans ((valid_eq P t).symm.trans h)⟩)
    else .lift (by omega) (.bit true))

theorem rawScan_eq (P : Port F) (p : RawIndex l → Plan X B i) :
    rawScan P p = raw F p := by
  unfold rawScan raw
  congr 1
  funext t
  by_cases h : keep F t = true <;> simp [h,valid_eq P t]

def find (P : Port F) (u : Link X l) (s : Side) (x : Arg X 3) : Plan X B 10 :=
  .flip (field P u s (fun y => .flip (eqArg x y)))

def matchSide (P : Port F) (u v : Link X l) (s : Side) : Plan X B 12 :=
  .both (field P u s (find P v s)) (field P v s (find P u s))

def projected (P : Port F) (v : Link X l) (s : Side) : Plan X B 16 :=
  .flip (rawScan P (fun i => .flip (matchSide P v (some (.inl i)) s)))

def allowedShift (P : Port F) (r : State X l) (z : Pair X) : Plan X B 17 :=
  let v : Link X l := some (.inr (r.a,r.b,z))
  .both (projected P v .pos) (projected P v .neg)

theorem shift_eq (P : Port F) (r : State X l) (z : Pair X) :
    allowedShift P r z = fits F (restore D r) (interpret D z) := by
  have he (u s) : find P u s = inField F (view D u) s := by
    funext x; rw [find,field_eq,inField]
  simp only [allowedShift,projected,matchSide,he,field_eq,rawScan_eq]
  rfl

def iterateRows (P : Port F) (r : State X l) (s : Source)
    (p : Link X l → Plan X B i) : Plan X B (rowGrade i) :=
  match s with
  | .input => .lift (by unfold rowGrade; omega) (rawScan P (fun j => p (some (.inl j))))
  | .proposed => .all D.listing.cells fun x => .all D.listing.cells fun y =>
      alt (.flip (allowedShift P r (x,y))) (p (some (.inr (r.a,r.b,(x,y)))))

theorem rows_eq (P : Port F) (r : State X l) (s : Source)
    (p : Link X l → Plan X B i) (q : Ref X l → Plan X B i) (h : ∀ a, p a = q (view D a)) :
    iterateRows P r s p = rows F (restore D r) s q := by
  have hp : p = fun a => q (view D a) := funext h
  subst p
  cases s <;> simp only [iterateRows,rawScan_eq,shift_eq] <;> rfl

end Grid.Physical.Wire
