import Grid.FetchJob

/-! A path round issues exactly one question even on a dummy or
failed step. The fuel is computed once from the active cells. -/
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

def countBit (P : Port F) (r : State X l) (f : Family) (j : ℕ) :=
  if h : j < X.card then getBit P r f (.active ⟨j,h⟩) else false

def limit (P : Port F) (r : State X l) (f : Family) : PathCounter X :=
  ⟨2 * min X.card (tally (countBit P r f) 0 X.card),by omega⟩

theorem limit_eq (P : Port F) (r : State X l) (f : Family) :
    limit P r f = (Wire.path P r f).fuel := by
  have he : countBit P r f = counts P r f := by
    funext j
    simp only [countBit,counts,(perform_spec P _ _ _).1,formula]
  apply Fin.ext
  simp only [limit,he,Wire.path]

def request : WalkRegisters X → IndexedChoice X → Job X
  | .inl _,some (false,u) => .active (low (X:=X) u)
  | .inr (_,x,_,_),some (true,v) => .edge x v
  | _,_ => .empty

def response (t : PathCounter X) (x : Bool) : IndexedWalkChecks X where
  startOK _ := x
  edgeOK _ _ := x
  emptyOK := x
  fuel := t
  flip := toggle (X:=X)

theorem one_feed (P : Port F) (r : State X l) (f : Family)
    (s : WalkRegisters X) (c : IndexedChoice X) :
    (response (X:=X) (limit P r f) (getBit P r f (request s c))).feed s c =
      (Wire.path P r f).feed s c := by
  rw [limit_eq,(perform_spec P _ _ _).1]
  rcases s with u|⟨a,x,k,h⟩ <;> rcases c with _|⟨(_|_),v⟩ <;> rfl

def walking (P : Port F) (r : State X l) (f : Family) (t : PathCounter X) :
    ℕ → WalkRegisters X → List Bool → ℕ → Meter (WalkRegisters X × List Bool)
  | 0,v,s,c => ⟨(v,s),c⟩
  | m+1,v,s,c =>
    let a := readChoice X s
    let x := getBit P r f (request v a)
    walking P r f t m ((response (X:=X) t x).feed v a) (s.drop (span X)) (c+1)

theorem walking_spec (P : Port F) (r : State X l) (f : Family) (m : ℕ)
    (v : WalkRegisters X) (s : List Bool) (c : ℕ) :
    walking P r f (limit P r f) m v s c =
      ⟨walkBits (Wire.path P r f) m v s,c+m⟩ := by
  induction m generalizing v s c with
  | zero => rfl
  | succ m ih => simp only [walking,one_feed,ih,walkBits,show c+1+m=c+(m+1) by omega]

def pathCall (P : Port F) (r : State X l) (f : Family) (s : List Bool) :=
  let t := limit P r f
  let k := 2*t.val+3
  let v : WalkRegisters X := if getBit P r f .empty then .inl 1 else .inl 0
  let a := walking P r f t k v s (X.card+1)
  (⟨(IndexedWalkChecks.accepted a.value.1,a.value.2.drop (span X*(4*X.card+3-k))),
    a.reads⟩ : Meter (Bool × List Bool))

theorem pathCall_spec (P : Port F) (r : State X l) (f : Family) (s : List Bool) :
    (pathCall P r f s).value = walkRequest (Wire.path P r f) s ∧
      (pathCall P r f s).reads ≤ 5*X.card+4 := by
  simp only [pathCall,walking_spec]
  simp only [limit_eq,(perform_spec P _ _ _).1]
  refine ⟨rfl,?_⟩
  have hh : (Wire.path P r f).fuel.val < 2*X.card+1 := (Wire.path P r f).fuel.isLt
  omega

end Grid.Physical.Fetch
