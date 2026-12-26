import Grid.StackRows

/-! Addressed instructions. The constructors have no input port.
Only opening an instruction or choosing a loop child accesses the
directory. This separates reloading a command from evaluating it. -/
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

inductive Node (X : Finset (Point (Fin d))) (l : List (Raw (Fin d) B)) where
  | leaf (v : Op X l)
  | flip (p : Node X l)
  | fork (both : Bool) (p q : Node X l)
  | many {m : ℕ} (a : Fold) (h : m ≤ B) (p : Fin m → Node X l)
  | terms (a : Fold) (h : l.length ≤ B) (p : RawIndex l → Node X l)
  | side (z : Option (RawIndex l)) (s : Side) (p : Fin X.card → Node X l)
  | width (u : Link X l) (a : Signed.Case)

def narrowTest (P : Port F) (u : Link X l) : Signed.Case → Meter Bool
  | .two =>
    let a := entries P u .pos
    let c := entries P u .neg
    ⟨decide (a.value + c.value ≤ 2),a.reads+c.reads⟩
  | .horn .horn => let a := entries P u .neg; ⟨decide (a.value ≤ 1),a.reads⟩
  | .horn .dualHorn => let a := entries P u .pos; ⟨decide (a.value ≤ 1),a.reads⟩
  | .general => ⟨true,0⟩

def accesses (M : ℕ) := 2+2*M*(M+1)

theorem narrowTest_spec (P : Port F) (u : Link X l) (a : Signed.Case) :
    (narrowTest P u a).value = narrow P u a ∧
      (narrowTest P u a).reads ≤ accesses B := by
  have ha := (entries_spec P u .pos).2
  have hc := (entries_spec P u .neg).2
  cases a with
  | horn k => cases k <;> simp only [narrowTest,narrow,(entries_spec P _ _).1,accesses] <;> exact ⟨True.intro,by nlinarith⟩
  | _ => simp only [narrowTest,narrow,(entries_spec P _ _).1,accesses]; exact ⟨True.intro,by nlinarith⟩

def code (P : Port F) : Node X l → Code X l
  | .leaf v => .leaf v
  | .flip p => .flip (code P p)
  | .fork a p q => .fork a (code P p) (code P q)
  | .many a h p => .many a h fun j => code P (p j)
  | .terms a h p => .many a h fun j =>
    if h : validTerm P j = true then
      code P (p ⟨j,(keep_eq F j).symm.trans ((valid_eq P j).symm.trans h)⟩)
    else .leaf (.bit (ReaderStep.every a))
  | .side z s p => .many .all ((readLen_eq P z s).trans_le (F.length_bound z s))
      fun j => code P (p (address P z s j))
  | .width u a => .leaf (.bit (narrow P u a))

def branch (P : Port F) (a : Fold) (p : RawIndex l → Node X l)
    (j : Fin l.length) : Meter (Node X l) :=
  let v := testRow P j
  if h : v.value = true then
    ⟨p ⟨j,(keep_eq F j).symm.trans ((valid_eq P j).symm.trans
      ((testRow_spec P j).1.symm.trans h))⟩,v.reads⟩
  else ⟨.leaf (.bit (ReaderStep.every a)),v.reads⟩

theorem branch_spec (P : Port F) (a : Fold) (p : RawIndex l → Node X l) (j : Fin l.length) :
    code P (branch P a p j).value =
      (if h : validTerm P j = true then
        code P (p ⟨j,(keep_eq F j).symm.trans ((valid_eq P j).symm.trans h)⟩)
      else .leaf (.bit (ReaderStep.every a))) ∧ (branch P a p j).reads ≤ accesses B := by
  have hh := (testRow_spec P j).2
  simp only [branch,(testRow_spec P _).1]
  split <;> exact ⟨rfl,by unfold accesses; dsimp; nlinarith⟩

end Grid.Physical.Fetch
