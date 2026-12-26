import Grid.DirectMasks

/-! Local geometric tests and quantified candidate rows. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

def sub (A : Input B d m t) (r : State m t) (U V : Mask) :=
  visit A r U (fun x => test A r x V)

theorem sub_code (P : Wire.Port F) (r : Wire.State X l) (U V : Mask) :
    sub (feed P) (erase r) U V = coded (Wire.includeIn P r U V) l :=
  visit_code _ _ _ _ _ (fun x => test_code P r x V)

def ask (A : Input B d m t) (r : State m t) : Scan.Test → Code B m t
  | .yes => .leaf (.bit true)
  | .member U f => test A r (askPoint r f) U
  | .subset U V => sub A r U V
  | .apart U V => visit A r U (fun x => .flip (test A r x V))
  | .nonempty U => .flip (visit A r U (fun _ => .leaf (.bit false)))
  | .narrow k => visitRows A r .proposed (fun u => .leaf (.bit (narrow A u k)))
  | .equal U V => .fork true (sub A r U V) (sub A r V U)

theorem ask_code (P : Wire.Port F) (r : Wire.State X l) (a : Scan.Test) :
    ask (feed P) (erase r) a = coded (Wire.inspect P r a) l := by
  cases a with
  | yes => rfl
  | member U f => simp only [ask,askPoint_eq,Wire.inspect,test_code]
  | subset U V => exact sub_code P r U V
  | apart U V =>
    simp only [ask,Wire.inspect]
    apply visit_code
    intro x; rw [coded_flip,test_code]
  | nonempty U =>
    simp only [ask,Wire.inspect,coded_flip]
    congr 1
    apply visit_code
    intro _; rfl
  | narrow k =>
    simp only [ask,Wire.inspect]
    apply rows_code
    intro u; rw [narrow_code]; rfl
  | equal U V => simp only [ask,Wire.inspect,coded_both,sub_code,sub_code]

def inv (f : Bool) (p : Code B m t) := if f then p.flip else p

theorem inv_code (a : Bool) (p : Plan X B i) (l : List (Raw (Fin d) B)) :
    inv a (coded p l) = coded (invert a p) l := by cases a <;> rfl

def pairs (A : Input B d m t) (f : Fold) (p : Pair m → Code B m t) : Code B m t :=
  .many f A.cells fun i => .many f A.cells fun j => p (i,j)

theorem pairs_code (P : Wire.Port F) (f : Fold) (p : Pair X.card → Code B X.card l.length)
    (q : Pair X.card → Dispatch.Code X l) (h : ∀ z, p z = relabel token (q z)) :
    pairs (feed P) f p = relabel token (Dispatch.pairs P f q) := by
  simp only [pairs,Dispatch.pairs,relabel,h]

def selectRow (A : Input B d m t) (r : State m t) (f : Fold) (s : Source)
    (p : Link m t → Code B m t) : Code B m t :=
  match s with
  | .input => raw A f (fun i => p (some (.inl i)))
  | .proposed => pairs A f (fun z =>
    .fork (!ReaderStep.every f) (inv (ReaderStep.every f) (shifts A r z))
      (p (some (.inr (r.a,r.b,z)))))

theorem select_code (P : Wire.Port F) (r : Wire.State X l) (f : Fold) (s : Source)
    (p : Link X.card l.length → Code B X.card l.length)
    (q : Wire.Link X l → Dispatch.Code X l) (h : ∀ u, p (eraseRow u) = relabel token (q u)) :
    selectRow (feed P) (erase r) f s p = relabel token (Dispatch.rows P r f s q) := by
  cases s with
  | input =>
    simp only [selectRow,Dispatch.rows]
    apply raw_code
    exact fun i => h (some (.inl i))
  | proposed =>
    simp only [selectRow,Dispatch.rows]
    apply pairs_code
    intro z
    rw [shifts_code]
    exact (by cases f <;> exact congrArg₂ (Tree.fork _) rfl (h (some (.inr (r.a,r.b,z)))))

end Grid.Physical.Direct
