import Grid.PhysicalBook

/-! Addressed iteration over the window and both projections. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}

variable {D : Tape X l} {k i j : ℕ}

def single (u : Ref X l) (s : Side) : Option (RawIndex l) :=
  match u with
  | none => none
  | some (.inl t) => some t
  | some (.inr (a,b,_)) => match s with | .pos => a | .neg => b

def move (D : Tape X l) (u : Ref X l) : Arg X 2 :=
  match u with
  | some (.inr (_,_,z)) => shifted D z
  | _ => ⟨[],by simp⟩

theorem single_meaning (u : Ref X l) (s : Side) :
    (single u s).map fetch = origin (unpack u) s := by
  rcases u with _|⟨t|⟨a,b,z⟩⟩ <;> cases s <;> rfl

@[simp] theorem move_meaning (D : Tape X l) (u : Ref X l) :
    denote D (move D u).val = delta (unpack u) := by
  rcases u with _|⟨_|⟨_,_,_⟩⟩ <;> simp [move,shifted,unpack,delta]

def scanField (F : Book D) (u : Ref X l) (s : Side)
    (p : Arg X 3 → Plan X B i) : Plan X B (i+1) :=
  let t := single u s
  .all (F.length_bound t s) (fun j =>
    p (Arg.add (cellArg ((F.list t s).get j)) (move D u)))

theorem plan_all {m : ℕ} (hm : m ≤ B) (p : Fin m → Plan X B k) :
    (Plan.all hm p).answer D = true ↔ ∀ j, (p j).answer D = true := by
  rw [Plan.answer,range_hit]

theorem field_plan (F : Book D) (u : Ref X l) (s : Side)
    (p : Arg X 3 → Plan X B i) (P : Point (Fin d) → Prop)
    (hp : ∀ a, (p a).answer D = true ↔ P (denote D a.val)) :
    (scanField F u s p).answer D = true ↔ ∀ x ∈ side s (lookup (unpack u)), P x := by
  rw [address_field,← single_meaning,shift,image_forall,scanField]
  simp only [plan_all,hp,Arg.add,denote_append,cell_meaning,move_meaning,
    ← list_hit,← F.list_read]
  constructor
  · intro h x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
    exact h j
  · intro h j
    exact h _ (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩)

def scanWindow (D : Tape X l) (p : Arg X 3 → Plan X B i) : Plan X B (i+1) :=
  .all D.listing.cells (fun j => p (Arg.raise (cellArg j) (by decide)))

theorem window_plan (D : Tape X l) (p : Arg X 3 → Plan X B i) (P : Point (Fin d) → Prop)
    (hp : ∀ a, (p a).answer D = true ↔ P (denote D a.val)) :
    (scanWindow D p).answer D = true ↔ ∀ x ∈ X, P x := by
  simp only [scanWindow,plan_all,hp,Arg.raise,cell_meaning]
  exact ⟨fun h x hx => by
    obtain ⟨i,hi⟩ := D.complete.2 ⟨x,hx⟩
    simpa [coords,hi] using h i,fun h i => h _ (D.cell i).property⟩

end Grid.Physical
