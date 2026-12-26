import Grid.StaticFrames
import Grid.StaticRunTraffic
import Grid.LiveProbeDecision

/-! Movement charges at terminal instructions of both controllers.
An equality executes the directory comparison. An assignment read
executes a seek. A consultation supplies a metered callback. -/
namespace Grid.Physical.Static.Charge
open Scan Direct Run
open Dispatch (Mark Stack Meter Machine)
variable {a b c e g h m t B d : ℕ}
variable (A : Input B d m t)

abbrev Caller (m t : ℕ) :=
  {a b : ℕ} → Sub a b m t → Direct.State a b → Family →
    List Bool → Meter (Bool × List Bool)

def action (o : Caller m t) : Oracle m t := fun u r l w => (o u r l w).value

def query (x y : Direct.Arg m) : Meter Bool :=
  match BookTape.compareBookInput (d:=d) A.bits x y with
  | none => ⟨false,2*A.bits.length⟩
  | some z => ⟨z.equal,2*A.bits.length+z.moves⟩

def TrueInput (A : Input B d m t) :=
  B ≤ A.bits.length ∧ BoundedPort A.bits ∧
  ∀ (x y : Direct.Arg m) (k : ℕ), x.length + y.length ≤ k →
    (query A x y).reads ≤ Fetch.queryMoves A.bits.length k

open SuccinctCost
theorem true_input {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
    {D : Tape X l} {F : Book D} (P : Wire.Port F) : TrueInput (feed P) := by
  refine ⟨by change B ≤ P.bits.length; exact P.valid.symm ▸ BookTape.bookTape_bound F,boundedBook P,?_⟩
  intro x y k hk
  obtain ⟨z,he,hz⟩ := Fetch.moves P x y hk
  unfold query
  simp only [feed,he]
  exact hz

def get (bits : List Bool) (x : Fin m) := (bits.get? x.val).getD false

theorem seek (bits : List Bool) (i : Fin m) : (Live.peek bits i.val).2 ≤ 2*m := by
  unfold Live.peek
  simp only [(ScanDigits.Cursor.skip_spec _ _).2]
  have := i.isLt
  omega

variable (bits : List Bool) (o : Caller m t)

def perform (u : Env a b m t) (r : Stack B) (s : List Bool) (p : Script a b) :
    Meter (Machine B) :=
  match p with
  | .equal x y =>
    let z := query A (u.asSub.arg x) (u.asSub.arg y)
    ⟨(.ret r z.value,s),z.reads⟩
  | .peek i =>
    let z := Live.peek bits (u.asSub.x i).val
    ⟨(.ret r z.1,s),z.2⟩
  | .consult st l =>
    let z := o u.asSub st l s
    ⟨(.ret r z.value.1,z.value.2),z.reads⟩
  | _ => enterRead A (get bits) (base A) (action o) u r s p

theorem perform_eq (u : Env a b m t) (r : Stack B) (s : List Bool) (p : Script a b) :
    (perform A bits o u r s p).value =
    enterScript A (get bits) (base A) (action o) u r s p := by
  cases p <;> try exact enterRead_value ..
  · rename_i x y
    simp only [perform,query,enterScript,base,Direct.operation,returnWith,ReaderStep.bit]
    cases BookTape.compareBookInput (d:=d) A.bits (u.asSub.arg x) (u.asSub.arg y) <;> rfl
  · rfl
  · simp only [perform,Live.peek_val]
    rfl

end Grid.Physical.Static.Charge
