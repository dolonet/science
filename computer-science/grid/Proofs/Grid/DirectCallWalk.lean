import Grid.DirectJob
import Grid.CircuitRunSize

/-! Read a local path certificate using only its indexed questions and
cell count. The caller implements the questions. The unread suffix is
passed on to the next reader. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open Dispatch (Meter)

abbrev CallChoice (m : ℕ) := Option (Bool × Cursor m)
abbrev CallFuel (m : ℕ) := Fin (2*m+1)
abbrev CallState (m : ℕ) := Fin 3 ⊕ (Cursor m × Cursor m × CallFuel m × Bool)

def callDigits (m : ℕ) := CircuitRun.binarySize (2*m+2)
def callSpan (m : ℕ) := callDigits m + 2

def parseCallChoice (m : ℕ) (s : List Bool) : CallChoice m :=
  match s with
  | true :: b :: t =>
    let x := ScanDigits.decode (t.take (callDigits m))
    if h : x < 2*m then some (b,⟨x,h⟩) else none
  | _ => none

def callCell {m : ℕ} (u : Cursor m) : Fin m :=
  ⟨u.val/2, by have := u.isLt; omega⟩

def callFlip {m : ℕ} (u : Cursor m) : Cursor m :=
  ⟨2*(callCell u).val + (!(decide (u.val%2 = 1))).toNat, by
    have := (callCell u).isLt
    have h : (!(decide (u.val%2 = 1))).toNat ≤ 1 := by
      cases decide (u.val%2 = 1) <;> decide
    omega⟩

def callQuery {m : ℕ} : CallState m → CallChoice m → Job m
  | .inl _, some (false,u) => .active (callCell u)
  | .inr (_,x,_,_), some (true,v) => .edge x v
  | _, _ => .empty

def callFeed {m : ℕ} (fuel : CallFuel m) (answer : Bool) :
    CallState m → CallChoice m → CallState m
  | .inl tag, choice =>
    if tag = 1 then .inl 1
    else if tag = 0 then
      match choice with
      | some (false,u) => if answer then .inr (u,u,fuel,false) else .inl 2
      | _ => .inl 2
    else .inl 2
  | .inr (base,here,remaining,returning), choice =>
    match choice with
    | some (true,v) =>
      if h : 0 < remaining.val then
        if answer then
          .inr (base,v,⟨remaining.val-1, by have := remaining.isLt; omega⟩,returning)
        else .inl 2
      else .inl 2
    | none =>
      if returning then
        if here = base then .inl 1 else .inl 2
      else
        if here = callFlip base then .inr (base,callFlip base,fuel,true) else .inl 2
    | some (false,_) => .inl 2

def callAccepted {m : ℕ} : CallState m → Bool
  | .inl tag => decide (tag = 1)
  | .inr _ => false

def callActive {m : ℕ} (get : Job m → Bool) (i : ℕ) : Bool :=
  if h : i < m then get (.active ⟨i,h⟩) else false

def callLimit {m : ℕ} (get : Job m → Bool) : CallFuel m :=
  ⟨2 * min m (tally (callActive get) 0 m), by omega⟩

def callWalk {m : ℕ} (get : Job m → Bool) (fuel : CallFuel m) (w : ℕ) :
    ℕ → CallState m → List Bool → ℕ → Meter (CallState m × List Bool)
  | 0,v,s,reads => ⟨(v,s),reads⟩
  | k+1,v,s,reads =>
    let choice := parseCallChoice m s
    let answer := get (callQuery v choice)
    callWalk get fuel w k (callFeed fuel answer v choice) (s.drop w) (reads+1)

def callPath {m : ℕ} (get : Job m → Bool) (s : List Bool) : Meter (Bool × List Bool) :=
  let fuel := callLimit get
  let k := 2*fuel.val+3
  let w := callSpan m
  let v : CallState m := if get .empty then .inl 1 else .inl 0
  let a := callWalk get fuel w k v s (m+1)
  ⟨(callAccepted a.value.1,a.value.2.drop (w*(4*m+3-k))),a.reads⟩

variable {d B : ℕ} {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

@[simp] theorem callSpan_eq : callSpan X.card = Wire.span X := by
  simp [callSpan,callDigits,Wire.span,Wire.digits]

theorem parseCallChoice_eq (s : List Bool) : parseCallChoice X.card s = Wire.readChoice X s := by
  rcases s with _|⟨b,_|⟨c,rest⟩⟩
  · rfl
  · cases b <;> rfl
  · cases b <;> simp only [parseCallChoice,callDigits,CircuitRun.binarySize_spec,Wire.readChoice,Wire.digits]

theorem callFeed_eq (fuel : CallFuel X.card) (answer : Bool)
    (v : CallState X.card) (c : CallChoice X.card) :
    callFeed fuel answer v c = (Fetch.response (X:=X) fuel answer).feed v c := by
  rcases v with v | ⟨a,x,k,h⟩ <;> rcases c with _|⟨(_|_),u⟩ <;> rfl

theorem callQuery_eq (v : CallState X.card) (c : CallChoice X.card) :
    callQuery v c = question (Fetch.request v c) := by
  rcases v with v | ⟨a,x,k,h⟩ <;> rcases c with _|⟨(_|_),u⟩ <;> rfl

theorem callLimit_eq (P : Wire.Port F) (r : Wire.State X l) (f : Family)
    (get : Job X.card → Bool)
    (h : ∀ a : Fetch.Job X, get (question a) = Fetch.getBit P r f a) :
    callLimit get = Fetch.limit P r f := by
  have ha : callActive get = Fetch.countBit P r f := by
    funext j
    by_cases hj : j < X.card
    · simp only [callActive,Fetch.countBit,dif_pos hj]
      exact h (.active ⟨j,hj⟩)
    · simp only [callActive,Fetch.countBit,dif_neg hj]
  simp only [callLimit,Fetch.limit,ha]

theorem callWalk_eq (P : Wire.Port F) (r : Wire.State X l) (f : Family)
    (get : Job X.card → Bool)
    (h : ∀ a : Fetch.Job X, get (question a) = Fetch.getBit P r f a)
    (fuel : CallFuel X.card) (k : ℕ) (v : CallState X.card) (s : List Bool) (reads : ℕ) :
    callWalk get fuel (callSpan X.card) k v s reads = Fetch.walking P r f fuel k v s reads := by
  induction k generalizing v s reads with
  | zero => rfl
  | succ k ih =>
    simp only [callWalk,Fetch.walking,parseCallChoice_eq,callQuery_eq,h,callFeed_eq,callSpan_eq]
    rw [← callSpan_eq (X:=X)]
    exact ih _ _ _

theorem callPath_eq (P : Wire.Port F) (r : Wire.State X l) (f : Family)
    (get : Job X.card → Bool)
    (h : ∀ a : Fetch.Job X, get (question a) = Fetch.getBit P r f a) (s : List Bool) :
    callPath get s = Fetch.pathCall P r f s := by
  have he : get .empty = Fetch.getBit P r f .empty := h .empty
  simp only [callPath,Fetch.pathCall,callLimit_eq P r f get h,he,callWalk_eq P r f get h]
  have ha : @callAccepted X.card = IndexedWalkChecks.accepted (X:=X) := by
    funext v
    cases v <;> rfl
  rw [callSpan_eq,ha]

end Grid.Physical.Direct
