import Grid.DirectJob

/-! Mapping the leaf alphabet commutes with every transition, including
unsuccessful stack lookups and all prefixes of a computation. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

variable {α β : Type}

def relabel (g : α → β) : Tree α B → Tree β B
  | .leaf v => .leaf (g v)
  | .flip p => .flip (relabel g p)
  | .fork a p q => .fork a (relabel g p) (relabel g q)
  | .many a h p => .many a h (fun j => relabel g (p j))

theorem down_map (g : α → β) (p : Tree α B) (a : Dispatch.Mark B) :
    Dispatch.down (relabel g p) a = (Dispatch.down p a).map (relabel g) := by
  cases p <;> cases a <;> try rfl
  simp only [Dispatch.down,relabel]
  split <;> rfl

theorem locate_map (g : α → β) (p : Tree α B) (r : Dispatch.Stack B) :
    Dispatch.locate (relabel g p) r = (Dispatch.locate p r).map (relabel g) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [Dispatch.locate,Dispatch.locate,ih]
    cases Dispatch.locate p r with
    | none => rfl
    | some q => exact down_map g q a

theorem step_map {g : α → β} {f : Dispatch.Action α} {h : Dispatch.Action β}
    (e : ∀ a, h (g a) = f a) (p : Tree α B) (v : Dispatch.Machine B) :
    Dispatch.step h (relabel g p) v = Dispatch.step f p v := by
  rcases v with ⟨r|⟨r,x⟩,s⟩
  · simp only [Dispatch.step,locate_map]
    cases Dispatch.locate p r with
    | none => rfl
    | some q =>
      cases q with
      | leaf a =>
        change (Dispatch.Control.ret r (h (g a) s).1,(h (g a) s).2) = _
        rw [e]; rfl
      | @many m _ _ _ => cases m <;> rfl
      | _ => rfl
  rfl

theorem drive_map {g : α → β} {f : Dispatch.Action α} {h : Dispatch.Action β}
    (e : ∀ a, h (g a) = f a) (p : Tree α B) (v : Dispatch.Machine B) (k : ℕ) :
    Dispatch.drive h (relabel g p) k v = Dispatch.drive f p k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [Dispatch.drive,Dispatch.drive,step_map e,ih]

def coded (p : Plan X B i) (l : List (Raw (Fin d) B)) :=
  relabel token (Dispatch.lower l p)

theorem coded_flip (p : Plan X B i) (l : List (Raw (Fin d) B)) :
    coded (.flip p) l = .flip (coded p l) := rfl
theorem coded_both (p : Plan X B i) (q : Plan X B j) (l : List (Raw (Fin d) B)) :
    coded (.both p q) l = .fork true (coded p l) (coded q l) := rfl
theorem coded_lift (p : Plan X B i) (l : List (Raw (Fin d) B)) (h : i ≤ j) :
    coded (.lift h p) l = coded p l := rfl

end Grid.Physical.Direct
