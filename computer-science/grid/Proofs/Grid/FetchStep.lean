import Grid.FetchDown

/-! A tick first reloads a command and then acts on its head.
The local operation itself has a separate evaluator. -/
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

def loopStart (a : Fold) (r : Stack B) : (m : ℕ) → m ≤ B → Control B
  | 0,_ => .ret r (ReaderStep.every a)
  | m+1,h => tick (ReaderStep.every a) (ReaderStep.every a) m h r

theorem loopStart_spec {m : ℕ} (a : Fold) (r : Stack B) (h : m ≤ B)
    (f : Action (Op X l)) (s : List Bool) (p : Fin m → Code X l) :
    (loopStart a r m h,s) = enter f r s (.many a h p) := by
  cases m <;> rfl

def beginNode (P : Port F) (f : Action (Op X l)) (r : Stack B) (s : List Bool) :
    Node X l → Meter (Machine B)
  | .leaf v => let t := f v s; ⟨(.ret r t.1,t.2),0⟩
  | .flip _ => ⟨(.enter (.neg::r),s),0⟩
  | .fork a _ _ => ⟨(.enter (.left a::r),s),0⟩
  | .many a h _ | .terms a h _ => ⟨(loopStart a r _ h,s),0⟩
  | .side z t _ => ⟨(loopStart .all r _ ((readLen_eq P z t).trans_le (F.length_bound z t)),s),1⟩
  | .width u a =>
    let z := narrowTest P u a
    let t := f (.bit z.value) s
    ⟨(.ret r t.1,t.2),z.reads⟩

theorem beginNode_spec (P : Port F) (f : Action (Op X l)) (r : Stack B)
    (s : List Bool) (q : Node X l) :
    (beginNode P f r s q).value = enter f r s (code P q) ∧
      (beginNode P f r s q).reads ≤ accesses B := by
  cases q with
  | leaf _ | flip _ | fork _ _ _ => exact ⟨rfl,Nat.zero_le _⟩
  | many _ _ _ | terms _ _ _ => exact ⟨loopStart_spec ..,Nat.zero_le _⟩
  | side _ _ _ => exact ⟨loopStart_spec ..,Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right ..)⟩
  | width u a =>
    simp only [beginNode,(narrowTest_spec P u a).1]
    exact ⟨rfl,(narrowTest_spec P u a).2⟩

def advance (P : Port F) (f : Action (Op X l)) (q : Node X l) : Machine B → Meter (Machine B)
  | (.ret r x,s) => ⟨(resume x r,s),0⟩
  | (.enter r,s) =>
    let z := reload P q r
    match z.value with
    | none => ⟨(.ret [] false,s),z.reads⟩
    | some p =>
      let y := beginNode P f r s p
      ⟨y.value,z.reads+y.reads⟩

theorem advance_spec (P : Port F) (f : Action (Op X l)) (q : Node X l) (v : Machine B) :
    (advance P f q v).value = Dispatch.step f (code P q) v ∧
      (advance P f q v).reads ≤ (depth v.1+1)*accesses B := by
  rcases v with ⟨r|⟨r,x⟩,s⟩
  · simp only [Dispatch.step,← (reload_spec P q r).1,Nat.succ_mul]
    simp only [advance]
    cases (reload P q r).value with
    | none => exact ⟨rfl,(reload_spec P q r).2.trans (Nat.le_add_right ..)⟩
    | some p =>
      exact ⟨(beginNode_spec P f r s p).1,
        Nat.add_le_add (reload_spec P q r).2 (beginNode_spec P f r s p).2⟩
  exact ⟨rfl,Nat.zero_le _⟩

end Grid.Physical.Fetch
