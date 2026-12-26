import Grid.WirePort

/-! No inverse directory lookup in the control registers. A translation
is carried as the two addresses that generated it, even when several
pairs denote the same vector. -/
namespace Grid.Physical.Wire
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}

abbrev Pair (X : Finset (Point (Fin d))) := Fin X.card × Fin X.card
abbrev Link (X : Finset (Point (Fin d))) (l : List (Raw (Fin d) B)) :=
  Option (Sum (RawIndex l) (Option (RawIndex l) × Option (RawIndex l) × Pair X))

structure State (X : Finset (Point (Fin d))) (l : List (Raw (Fin d) B)) where
  a : Option (RawIndex l)
  b : Option (RawIndex l)
  t : Link X l
  u : Link X l
  x : Option (Fin X.card)
  z : Option (Pair X)

def get (r : State X l) : Slot → Link X l
  | .a => r.a.map Sum.inl
  | .b => r.b.map Sum.inl
  | .t => r.t
  | .u => r.u

def originAt (a : Link X l) (s : Side) : Option (RawIndex l) :=
  match a with
  | none => none
  | some (.inl t) => some t
  | some (.inr (i,j,_)) => match s with | .pos => i | .neg => j

def pairAt (z : Pair X) : Arg X 2 := ⟨[⟨z.1,false⟩,⟨z.2,true⟩],le_rfl⟩

def extra (u : Link X l) : Arg X 2 :=
  match u with
  | some (.inr (_,_,z)) => pairAt z
  | _ => ⟨[],by simp⟩

def displacement (r : State X l) : Arg X 2 :=
  (r.z.map pairAt).getD ⟨[],by simp⟩

def point (r : State X l) : Arg X 1 :=
  (r.x.map cellArg).getD ⟨[],by simp⟩

def interpret (D : Tape X l) (z : Pair X) : Offset X := (D.cell z.1,D.cell z.2)

def view (D : Tape X l) : Link X l → Ref X l
  | none => none
  | some (.inl i) => some (.inl i)
  | some (.inr (i,j,z)) => some (.inr (i,j,interpret D z))

def restore (D : Tape X l) (r : State X l) : Reg X l :=
  ⟨r.a,r.b,view D r.t,view D r.u,r.x.map D.cell,r.z.map (interpret D)⟩

theorem get_eq (D : Tape X l) (r : State X l) (s : Slot) :
    view D (get r s) = (restore D r).get s := by
  cases s <;> simp only [restore,get,Reg.get]
  · cases r.a <;> rfl
  · cases r.b <;> rfl

theorem origin_eq (D : Tape X l) (u : Link X l) (s : Side) :
    originAt u s = single (view D u) s := by
  rcases u with _|⟨_|⟨_,_,_⟩⟩ <;> cases s <;> rfl

theorem pair_eq (D : Tape X l) (z : Pair X) :
    pairAt z = shifted D (interpret D z) := by
  apply Subtype.ext
  simp [pairAt,shifted,interpret,shiftBy,named,diff,inverse,locate_at,ScanDigits.SignedRow.flip]

theorem extra_eq (D : Tape X l) (u : Link X l) :
    extra u = move D (view D u) := by
  rcases u with _|⟨_|⟨_,_,z⟩⟩
  · rfl
  · rfl
  · exact pair_eq D z

theorem displacement_eq (D : Tape X l) (r : State X l) :
    displacement r = (⟨zval D (restore D r),z_length D _⟩ : Arg X 2) := by
  cases hz : r.z with
  | none => simp [displacement,restore,zval,hz]
  | some z =>
    simp only [displacement,hz,Option.map_some,Option.getD_some,pair_eq D,restore,zval]
    exact pair_eq D z

theorem point_eq (D : Tape X l) (r : State X l) :
    point r = (⟨xval D (restore D r),x_length D _⟩ : Arg X 1) := by
  apply Subtype.ext
  cases hx : r.x <;> simp [point,restore,xval,hx,named,cellArg,locate_at]

end Grid.Physical.Wire
