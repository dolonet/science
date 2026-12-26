import Grid.LiveWitness
import Grid.LiveVectors

/-! Local requests on the numbered input. Horn vector lookups and
general image lookups use cursor scans. Horn passes are a tail loop.
Both witness-reading branches preserve the advanced witness head. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn
open Grid.ScanDigits (Cursor)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

def updateCommand (D : Tape X l) (r : State X l) (f : Family) (kind : Kind)
    (v : Vec X) (j : Fin X.card) :=
  Node.fork true (atCell D r f j)
    (eitherNode (.leaf (.bit (vectorBit v j)))
      (force D r f (premise D r f (vectorBit v) kind) (excludeAt j kind)))

theorem updateCommand_eq (D : Tape X l) (r : State X l) (f : Family) (kind : Kind)
    (v : Vec X) (j : Fin X.card) :
    updateCommand D r f kind v j = updateCell D r f kind v j := by
  have H : vectorBit v = atBit (X := X) v := funext (vectorBit_eq v)
  simp only [updateCommand,updateCell,H]

def finalCondition (D : Tape X l) (r : State X l) (f : Family) (v : Vec X) : Kind → Query X B 20
  | .horn => fun s x =>
    .lift (by decide) (invert (!s) (mark D r f (vectorBit v) x))
  | .dualHorn => fun s x =>
    if s then .lift (by decide) (.both (site D r f x) (.flip (mark D r f (vectorBit v) x)))
    else .lift (by decide) (alt (.flip (site D r f x)) (mark D r f (vectorBit v) x))

theorem finalCondition_eq (D : Tape X l) (r : State X l) (f : Family) (v : Vec X)
    (kind : Kind) : finalCondition D r f v kind = finalQuery D r f v kind := by
  have H : vectorBit v = atBit (X := X) v := funext (vectorBit_eq v)
  cases kind <;> simp only [finalCondition,finalQuery,H]

def commandOn (D : Tape X l) (r : State X l) (f : Family) : Job X → Node X l
  | .propagate k v j => updateCommand D r f k v j
  | .final k v => Fetch.test D r f (finalCondition D r f v k)
  | .image t =>
    let v := fun j : Fin X.card => (peek t j.val).1
    Fetch.test D r f (i:=17) (fun u x => invert (!u) (mark D r f v x))
  | .active j => command D r f (.active j)
  | .edge a c => command D r f (.edge a c)
  | .empty => command D r f .empty

theorem commandOn_eq (D : Tape X l) (r : State X l) (f : Family) (a : Job X) :
    commandOn D r f a = command D r f a := by
  cases a <;> simp [commandOn,command,updateCommand_eq,finalCondition_eq,peek_val]

def performOn (P : Port F) (r : State X l) (f : Family) (a : Job X) :=
  issue P (operation P .plain) (commandOn D r f a) [] 38

theorem performOn_eq (P : Port F) (r : State X l) (f : Family) (a : Job X) :
    performOn P r f a = perform P r f a := by
  rw [performOn,perform,commandOn_eq]

def bitOn (P : Port F) (r : State X l) (f : Family) (a : Job X) :=
  output (performOn P r f a).value.1

theorem bitOn_eq (P : Port F) (r : State X l) (f : Family) (a : Job X) :
    bitOn P r f a = getBit P r f a := by rw [bitOn,performOn_eq,getBit]

def vectorStep (P : Port F) (r : State X l) (f : Family) (k : Kind) (z : Meter (Vec X)) :
    Meter (Vec X) :=
  ⟨buildVector (fun j => bitOn P r f (.propagate k z.value j)),z.reads+X.card⟩

def vectorRounds (P : Port F) (r : State X l) (f : Family) (k : Kind) :
    ℕ → Meter (Vec X) → Meter (Vec X)
  | 0,v => v
  | j+1,v => vectorRounds P r f k j (vectorStep P r f k v)

theorem vectorRounds_rotate (P : Port F) (r : State X l) (f : Family) (k : Kind)
    (j : ℕ) (v : Meter (Vec X)) :
    vectorRounds P r f k j (vectorStep P r f k v) =
      vectorStep P r f k (vectorRounds P r f k j v) := by
  induction j generalizing v with
  | zero => rfl
  | succ _ ih => exact ih _

def vectorRun (P : Port F) (r : State X l) (f : Family) (k : Kind) (j : ℕ) :=
  vectorRounds P r f k j ⟨buildVector (fun _ => false),0⟩

theorem vectorRun_exact (P : Port F) (r : State X l) (f : Family) (k : Kind) (j : ℕ) :
    vectorRun P r f k j = Fetch.vectors P r f k j := by
  induction j with
  | zero => simp [vectorRun,vectorRounds,buildVector_eq,Fetch.vectors]
  | succ j ih =>
    change vectorRounds P r f k j (vectorStep P r f k ⟨buildVector (fun _ => false),0⟩) = _
    rw [vectorRounds_rotate]
    change vectorStep P r f k (vectorRun P r f k j) = _
    rw [ih]
    simp only [vectorStep,buildVector_eq,bitOn_eq,Fetch.vectors]

def requestWithHead (P : Port F) (r : State X l) (f : Family) :
    Engine → Cursor → Meter (Bool × Cursor)
  | .plain,c => ⟨(false,c),0⟩
  | .horn k,c =>
    let v := vectorRun P r f k ((Fetch.limit P r f).val / 2)
    ⟨(!bitOn P r f (.final k v.value),c),X.card+v.reads+1⟩
  | .path,c => pathForward P r f c
  | .counterexample,c =>
    let p := prefixRead X.card c []
    ⟨(bitOn P r f (.image p.1),p.2),1⟩

def requestSpan (X : Finset (Point (Fin d))) : Engine → ℕ
  | .plain | .horn _ => 0
  | .path => pathSpan X
  | .counterexample => X.card

theorem requestWithHead_exact (P : Port F) (r : State X l) (f : Family) (b : Engine) (c : Cursor) :
    let a := requestWithHead P r f b c
    let old := requestCall P r f b c.unread
    (a.value.1,a.value.2.unread) = old.value ∧ a.reads = old.reads ∧
      a.value.2.position = c.position + min (requestSpan X b) c.unread.length := by
  cases b with
  | plain => simp [requestWithHead,requestCall,requestSpan]
  | horn k => simp [requestWithHead,requestCall,requestSpan,vectorRun_exact,bitOn_eq]
  | path => exact pathForward_exact P r f c
  | counterexample =>
    simp only [requestWithHead,requestCall,requestSpan,prefixRead_exact,List.reverse_nil,
      List.nil_append,bitOn_eq,(Cursor.skip_spec _ _).1,(Cursor.skip_spec _ _).2]
    exact ⟨trivial,trivial,trivial⟩

def actionOn (P : Port F) (b : Engine) : Action (Op X l)
  | .check r f => fun s =>
    let a := requestWithHead P r f b ⟨s,0⟩
    (a.value.1,a.value.2.unread)
  | .bit x => ReaderStep.bit x
  | .equal a c => ReaderStep.bit
      (((BookTape.compareBookInput (d:=d) P.bits a c).map ScanDigits.Comparison.equal).getD false)

theorem actionOn_eq (P : Port F) (b : Engine) : actionOn P b = act P b := by
  funext a s
  cases a with
  | check r f => exact (requestWithHead_exact P r f b ⟨s,0⟩).1
  | bit | equal => rfl

end Grid.Physical.Live
