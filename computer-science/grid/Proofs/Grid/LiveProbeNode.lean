import Grid.LiveLocal

/-! Keep assignment lookup indices until the nested controller
executes the leaf. An indexed leaf uses the local check instruction;
the inner controller interprets it as a vector read. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn
variable {d B : ℕ} {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

abbrev Probe (X : Finset (Point (Fin d))) (l : List (Raw (Fin d) B)) := Fin X.card → Node X l
abbrev ProbeQuery (X : Finset (Point (Fin d))) (l : List (Raw (Fin d) B)) := Bool → Arg X 5 → Node X l

def probeMark (D : Tape X l) (r : State X l) (f : Family) (read : Probe X l) (x : Arg X 5) :=
  Node.fork true (purePlan l (site D r f x))
    (.flip (.many .all D.listing.cells fun j =>
      .flip (.fork true (purePlan l (eqArg x (cellArg j))) (read j))))

def valueProbe (v : Fin X.card → Bool) : Probe X l := fun j => .leaf (.bit (v j))

theorem probeMark_value (D : Tape X l) (r : State X l) (f : Family)
    (v : Fin X.card → Bool) (x : Arg X 5) :
    probeMark D r f (valueProbe v) x = purePlan l (mark D r f v x) := rfl

def probeConstraint (r : State X l) (f : Family) (p : ProbeQuery X l) (u : Link X l) :=
  Node.fork true
    (onField u .pos (fun x => p true (x.add (adjust r f))))
    (onField u .neg (fun x => p false (x.add (adjust r f))))

def probeTest (D : Tape X l) (r : State X l) (f : Family) (p : ProbeQuery X l) :=
  Node.fork true
    (onField r.t .pos (fun x => .flip (p false (x.raise (by decide)))))
    (.fork true
      (onField r.t .neg (fun x => .flip (p true (x.raise (by decide)))))
      (onList D r f.source (fun u => .flip (probeConstraint r f p u))))

def probeUnit (p q : ProbeQuery X l) (s : Bool) (x : Arg X 3) :=
  let y := x.raise (b:=5) (by decide)
  Node.fork true (p s y) (.flip (q s y))

def probeForce (D : Tape X l) (r : State X l) (f : Family) (p q : ProbeQuery X l) :=
  Node.flip (.fork true
    (onField r.t .pos (fun x => .flip (probeUnit p q false x)))
    (.fork true (onField r.t .neg (fun x => .flip (probeUnit p q true x)))
      (onList D r f.source (fun u =>
        .flip (.fork true (probeConstraint r f p u) (.flip (probeConstraint r f q u)))))))

def probePremise (D : Tape X l) (r : State X l) (f : Family) (read : Probe X l) :
    Kind → ProbeQuery X l
  | .horn => fun s x => if s then probeMark D r f read x else .leaf (.bit true)
  | .dualHorn => fun s x => if s then purePlan l (site D r f x)
    else eitherNode (.flip (purePlan l (site D r f x))) (probeMark D r f read x)

def probeFinal (D : Tape X l) (r : State X l) (f : Family) (read : Probe X l) :
    Kind → ProbeQuery X l
  | .horn => fun s x => negIf (!s) (probeMark D r f read x)
  | .dualHorn => fun s x => if s then
    .fork true (purePlan l (site D r f x)) (.flip (probeMark D r f read x))
    else eitherNode (.flip (purePlan l (site D r f x))) (probeMark D r f read x)

def probeUpdate (D : Tape X l) (r : State X l) (f : Family) (k : Kind)
    (read : Probe X l) (j : Fin X.card) :=
  Node.fork true (atCell D r f j)
    (eitherNode (read j) (probeForce D r f (probePremise D r f read k)
      (fun s x => purePlan l (excludeAt j k s x))))

theorem probeForce_value (D : Tape X l) (r : State X l) (f : Family) (p q : Query X B 20) :
    probeForce D r f (fun s x => purePlan l (p s x)) (fun s x => purePlan l (q s x)) =
      force D r f p q := rfl

theorem probePremise_value (D : Tape X l) (r : State X l) (f : Family)
    (v : Fin X.card → Bool) (k : Kind) :
    probePremise D r f (valueProbe v) k = fun s x => purePlan l (premise D r f v k s x) := by
  funext s x
  cases k <;> cases s <;> rfl

theorem probeFinal_value (D : Tape X l) (r : State X l) (f : Family) (v : Vec X) (k : Kind) :
    probeFinal D r f (valueProbe (atBit (X:=X) v)) k = fun s x => purePlan l (finalQuery D r f v k s x) := by
  funext s x
  cases k <;> cases s <;> rfl

theorem probeUpdate_value (D : Tape X l) (r : State X l) (f : Family) (v : Vec X)
    (j : Fin X.card) (k : Kind) :
    probeUpdate D r f k (valueProbe (atBit (X:=X) v)) j = updateCell D r f k v j := by
  rw [probeUpdate,probePremise_value,probeForce_value]
  rfl

def indexProbe (r : State X l) (f : Family) : Probe X l :=
  fun j => .leaf (.check {r with x := some j} f)

def queryBitsOf : Job X → List Bool
  | .propagate _ v _ | .final _ v => v.val
  | .image t => t
  | _ => []

def jobWith (D : Tape X l) (r : State X l) (f : Family) (read : Probe X l) (a : Job X) : Node X l :=
  match a with
  | .propagate k _ j => probeUpdate D r f k read j
  | .final k _ => probeTest D r f (probeFinal D r f read k)
  | .image _ => probeTest D r f (fun s x => negIf (!s) (probeMark D r f read x))
  | a => command D r f a

theorem jobWith_value (D : Tape X l) (r : State X l) (f : Family) (a : Job X) :
    jobWith D r f (valueProbe (fun j => ((queryBitsOf a).get? j.val).getD false)) a = command D r f a := by
  have h (v : Vec X) : (fun j : Fin X.card => (v.val.get? j.val).getD false) = atBit (X:=X) v := by
    funext j
    rw [List.get?_eq_get (h := v.property.symm ▸ j.isLt)]
    rfl
  cases a with
  | propagate k v j => simp only [jobWith,queryBitsOf,h,probeUpdate_value,command]
  | final k v => simp only [jobWith,queryBitsOf,h,probeFinal_value]; rfl
  | image t =>
    let v := fun j : Fin X.card => (t.get? j.val).getD false
    have H : (fun s x => negIf (!s) (probeMark D r f (valueProbe v) x)) =
        fun s x => purePlan l (invert (!s) (mark D r f v x)) := by
      funext s x
      cases s <;> rfl
    simp only [jobWith,queryBitsOf,command]
    change probeTest D r f (fun s x => negIf (!s) (probeMark D r f (valueProbe v) x)) = _
    rw [H]
    rfl
  | _ => rfl

end Grid.Physical.Live
