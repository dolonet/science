import Grid.ScanRange

/-! Term slots keep indices in the original listing, even when two rows
denote the same term. A projection is read by a pass over its literals. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

abbrev Ref (X : Finset (Point ι)) (l : List (Raw ι B)) :=
  Option (RawIndex l ⊕ (Option (RawIndex l) × Option (RawIndex l) × Offset X))

structure Reg (X : Finset (Point ι)) (l : List (Raw ι B)) where
  a : Option (RawIndex l)
  b : Option (RawIndex l)
  t : Ref X l
  u : Ref X l
  x : Option ↥X
  z : Option (Offset X)

def unpack (e : Ref X l) : Address X (prune (input l)) :=
  match e with
  | none => none
  | some (.inl t) => some (.inl (fetch t))
  | some (.inr (i,j,z)) => some (.inr (i.map fetch,j.map fetch,z))

def Reg.frame (r : Reg X l) : Frame X (prune (input l)) :=
  ⟨r.a.map fetch,r.b.map fetch,unpack r.t,unpack r.u,r.x,r.z⟩

def Reg.get (r : Reg X l) : Slot → Ref X l
  | .a => r.a.map Sum.inl
  | .b => r.b.map Sum.inl
  | .t => r.t
  | .u => r.u

theorem get_unpack (r : Reg X l) (i : Slot) :
    unpack (r.get i) = register r.frame i := by
  cases i with
  | a => cases ha : r.a <;> simp [Reg.get,Reg.frame,ha,unpack,register]
  | b => cases hb : r.b <;> simp [Reg.get,Reg.frame,hb,unpack,register]
  | _ => rfl

def readList (i : Option (RawIndex l)) (s : Side) : List (Point ι) :=
  match i with
  | none => []
  | some j => match s with
    | .pos => (l.get j.val).pos
    | .neg => (l.get j.val).neg

theorem list_hit (i : Option (RawIndex l)) (s : Side) (x : Point ι) :
    x ∈ readList i s ↔ x ∈ side s (direct (i.map fetch)) := by
  cases i <;> cases s <;> simp [readList,side,direct,fetch,Raw.term]

theorem list_size (i : Option (RawIndex l)) (s : Side) :
    (readList i s).length ≤ B := by
  cases i with
  | none => exact Nat.zero_le _
  | some j =>
    cases s with
    | pos => exact (l.get j.val).hp
    | neg => exact (l.get j.val).hn

def fields (a : Ref X l) (s : Side) : All (Point ι) :=
  fun p => match a with
    | none => true
    | some (.inl t) => (readList (some t) s).all p
    | some (.inr (i,j,z)) =>
      (readList (match s with | .pos => i | .neg => j) s).all (fun x => p (x+vector z))

theorem fields_hit (a : Ref X l) (s : Side) (p : Point ι → Bool) :
    fields a s p = true ↔ ∀ x ∈ side s (lookup (unpack a)), p x = true := by
  rcases a with _|⟨t|⟨i,j,z⟩⟩ <;> cases s <;>
    simp only [fields,List.all_eq_true,list_hit,unpack,side,lookup,direct,Option.map,
      shift,mem_image,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂] <;> simp

theorem reg_hit (r : Reg X l) (i : Slot) (s : Side) (p : Point ι → Bool) :
    fields (r.get i) s p = true ↔ ∀ x ∈ (Mask.field i s).eval r.frame.decode, p x = true := by
  rw [fields_hit,get_unpack,register_at]
  cases s <;> rfl

end Grid.Scan
