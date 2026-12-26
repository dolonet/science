import Grid.LiveCounters
import Grid.CircuitRunSize

/-! The witness is a one-way external tape. Reading one choice returns
the advanced head of that same pass. Padding uses the same head, so
the consumed block and the number of moves agree even on a short
witness. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch
open Grid.ScanDigits (Cursor decode shiftBit)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

def choiceWidth (X : Finset (Point (Fin d))) := Grid.CircuitRun.binarySize (2*X.card+2)

@[simp] theorem choiceWidth_eq (X : Finset (Point (Fin d))) : choiceWidth X = digits X := by
  simp [choiceWidth,digits]

def readChoiceForward (X : Finset (Point (Fin d))) (c : Cursor) : IndexedChoice X × Cursor :=
  match c.unread with
  | true :: b :: t =>
    let z := (Cursor.mk t (c.position+2)).read (choiceWidth X) 0
    ((if h : z.1 < 2*X.card then some (b,⟨z.1,h⟩) else none),z.2)
  | _ => (none,c.skip (choiceWidth X+2))

theorem readChoiceForward_exact (X : Finset (Point (Fin d))) (c : Cursor) :
    readChoiceForward X c = (readChoice X c.unread,c.skip (span X)) := by
  obtain ⟨bits,pos⟩ := c
  cases bits with
  | nil => simp [readChoiceForward,readChoice,span]
  | cons a t =>
    cases a with
    | false => simp [readChoiceForward,readChoice,span]
    | true =>
      cases t with
      | nil => simp [readChoiceForward,readChoice,span]
      | cons b t =>
        dsimp only [readChoiceForward,readChoice]
        rw [choiceWidth_eq,(Cursor.read_spec _ _ _).1,(Cursor.read_spec _ _ _).2]
        rfl

theorem skip_add (c : Cursor) (i j : ℕ) : (c.skip i).skip j = c.skip (i+j) := by
  induction i generalizing c with
  | zero => simp [Cursor.skip]
  | succ i ih =>
    obtain ⟨bits,pos⟩ := c
    cases bits with
    | nil =>
      cases j <;> rfl
    | cons b bits =>
      rw [show i+1+j = (i+j)+1 by omega]
      exact ih ⟨bits,pos+1⟩

def walkForward (P : Port F) (r : State X l) (f : Family) (t : PathCounter X) :
    ℕ → WalkRegisters X → Cursor → ℕ → Meter (WalkRegisters X × Cursor)
  | 0,v,s,asked => ⟨(v,s),asked⟩
  | j+1,v,s,asked =>
    let a := readChoiceForward X s
    let x := getBit P r f (Fetch.request v a.1)
    walkForward P r f t j ((response (X:=X) t x).feed v a.1) a.2 (asked+1)

theorem walkForward_exact (P : Port F) (r : State X l) (f : Family) (t : PathCounter X)
    (j : ℕ) (v : WalkRegisters X) (s : Cursor) (asked : ℕ) :
    let a := walkForward P r f t j v s asked
    let old := walking P r f t j v s.unread asked
    a.value = (old.value.1,s.skip (span X*j)) ∧ a.reads = asked+j := by
  induction j generalizing v s asked with
  | zero => simp [walkForward,walking,Cursor.skip]
  | succ j ih =>
    rw [walkForward,readChoiceForward_exact,walking]
    dsimp only
    have H := ih ((response (X:=X) t (getBit P r f (Fetch.request v (readChoice X s.unread)))).feed
      v (readChoice X s.unread)) (s.skip (span X)) (asked+1)
    dsimp only at H
    rw [(Cursor.skip_spec _ _).1,skip_add,Nat.add_comm (span X) (span X*j),← Nat.mul_succ] at H
    exact ⟨H.1,by rw [H.2]; omega⟩

def pathForward (P : Port F) (r : State X l) (f : Family) (s : Cursor) :
    Meter (Bool × Cursor) :=
  let t := Fetch.limit P r f
  let k := 2*t.val+3
  let v : WalkRegisters X := if getBit P r f .empty then .inl 1 else .inl 0
  let a := walkForward P r f t k v s (X.card+1)
  let c := a.value.2.skip (span X*(4*X.card+3-k))
  ⟨(IndexedWalkChecks.accepted a.value.1,c),a.reads⟩

def pathSpan (X : Finset (Point (Fin d))) := span X*(4*X.card+3)

theorem pathForward_exact (P : Port F) (r : State X l) (f : Family) (c : Cursor) :
    let a := pathForward P r f c
    let old := pathCall P r f c.unread
    (a.value.1,a.value.2.unread) = old.value ∧ a.reads = old.reads ∧
      a.value.2.position = c.position + min (pathSpan X) c.unread.length := by
  dsimp only [pathForward,pathCall]
  let t := Fetch.limit P r f
  let k := 2*t.val+3
  let v : WalkRegisters X := if getBit P r f .empty then .inl 1 else .inl 0
  let a := walkForward P r f t k v c (X.card+1)
  let old := walking P r f t k v c.unread (X.card+1)
  have he := walkForward_exact P r f t k v c (X.card+1)
  have hf : old.reads = X.card+1+k := by
    dsimp only [old,t]
    rw [walking_spec]
  have hk : k ≤ 4*X.card+3 := by
    have := t.isLt
    dsimp only [k]
    omega
  have hp : span X * k + span X*(4*X.card+3-k) = pathSpan X := by
    rw [← Nat.mul_add,Nat.add_sub_of_le hk,pathSpan]
  change ((IndexedWalkChecks.accepted a.value.1,
      (a.value.2.skip (span X*(4*X.card+3-k))).unread) =
        (IndexedWalkChecks.accepted old.value.1,old.value.2.drop (span X*(4*X.card+3-k)))) ∧
    a.reads = old.reads ∧ (a.value.2.skip (span X*(4*X.card+3-k))).position =
      c.position+min (pathSpan X) c.unread.length
  have ha := he.1
  change a.value = (old.value.1,c.skip (span X*k)) at ha
  have hm := walking_spec P r f k v c.unread (X.card+1)
  have hx : old.value.2 = c.unread.drop (span X*k) := by
    obtain ⟨_,_,hh⟩ := walkBits_sound (Wire.path P r f) k v c.unread
    rw [show old = walking P r f (Fetch.limit P r f) k v c.unread (X.card+1) from rfl,hm,hh]
  rw [ha,hf,skip_add,hp,(Cursor.skip_spec _ _).2,hx,List.drop_drop,(Cursor.skip_spec _ _).1]
  rw [Nat.add_comm (span X * (4*X.card+3-k)) (span X*k),hp]
  exact ⟨rfl,he.2,rfl⟩

end Grid.Physical.Live
