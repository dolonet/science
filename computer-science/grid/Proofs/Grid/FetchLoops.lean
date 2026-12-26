import Grid.FetchRun

/-! Generating the instruction templates without consulting the tape.
Only signed occurrences and term validity need data-dependent loops. -/
namespace Grid.Physical.Fetch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire Dispatch

def purePlan (l : List (Raw (Fin d) B)) : {i : ℕ} → Plan X B i → Node X l
  | _, .bit v => .leaf (.bit v)
  | _, .same a c _ => .leaf (.equal a c)
  | _, .flip p => .flip (purePlan l p)
  | _, .both p q => .fork true (purePlan l p) (purePlan l q)
  | _, .all h p => .many .all h (fun j => purePlan l (p j))
  | _, .lift _ p => purePlan l p

theorem pure_code (P : Port F) (p : Plan X B i) : code P (purePlan l p) = lower l p := by
  induction p <;> simp only [code,purePlan,lower, *]

def eitherNode (p q : Node X l) := Node.flip (.fork true (.flip p) (.flip q))

def negIf (w : Bool) (p : Node X l) := if w then p.flip else p

theorem negIf_code (P : Port F) (w : Bool) (p : Node X l) (q : Plan X B i)
    (h : code P p = lower l q) : code P (negIf w p) = lower l (invert w q) := by
  cases w <;> simp [negIf,invert,code,lower,h]

def onField (u : Link X l) (s : Side) (p : Arg X 3 → Node X l) :=
  Node.side (originAt u s) s (fun j => p ((cellArg j).add (extra u)))

def onWindow (D : Tape X l) (p : Arg X 3 → Node X l) :=
  Node.many .all D.listing.cells fun j => p ((cellArg j).raise (by decide))

def matchAt (u v : Link X l) (s : Side) :=
  onField u s fun x => .flip (onField v s (fun y => .flip (.leaf (.equal x.val y.val))))

def projection (D : Tape X l) (v : Link X l) (s : Side) :=
  Node.flip (.terms .all D.listing.terms (fun t =>
    .flip (.fork true (matchAt v (some (.inl t)) s) (matchAt (some (.inl t)) v s))))

def permissible (D : Tape X l) (r : State X l) (z : Pair X) :=
  let v : Link X l := some (.inr (r.a,r.b,z))
  Node.fork true (projection D v .pos) (projection D v .neg)

theorem lower_if (l : List (Raw (Fin d) B)) (a : Prop) [Decidable a]
    (p : a → Plan X B i) (q : ¬ a → Plan X B i) :
    lower l (if h : a then p h else q h) =
      if h : a then lower l (p h) else lower l (q h) := by
  split <;> rfl

theorem shift_code (P : Port F) (r : State X l) (z : Pair X) :
    code P (permissible D r z) = lower l (allowedShift P r z) := by
  simp only [permissible,projection,matchAt,onField,code,allowedShift,projected,matchSide,
    find,field,each,eqArg,rawScan,lower_if,lower]
  rfl

def onList (D : Tape X l) (r : State X l) (s : Source)
    (p : Link X l → Node X l) : Node X l :=
  match s with
  | .input => .terms .all D.listing.terms (fun t => p (some (.inl t)))
  | .proposed => .many .all D.listing.cells fun i => .many .all D.listing.cells fun j =>
      eitherNode (.flip (permissible D r (i,j))) (p (some (.inr (r.a,r.b,(i,j)))))

theorem list_code (P : Port F) (r : State X l) (s : Source)
    (p : Link X l → Node X l) (q : Link X l → Plan X B i)
    (h : ∀ u, code P (p u) = lower l (q u)) :
    code P (onList D r s p) = lower l (iterateRows P r s q) := by
  cases s with
  | input => simp only [onList,code,h,iterateRows,rawScan,lower_if,lower]; rfl
  | proposed =>
    rw [onList,iterateRows]
    rw [code,lower]
    congr 1
    funext a
    rw [code,lower]
    congr 1
    funext c
    rw [eitherNode,alt,code,code,code,code,code,shift_code,h]
    rfl

end Grid.Physical.Fetch
