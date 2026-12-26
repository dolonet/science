import Grid.StaticRunSpace

/-! Read a single length or reference from the binary directory and
return the movement of that same access. Row validation and duplicate
counting pass an explicit measured reference reader through their
nested scans. -/
namespace Grid.Physical.Static.Run
open Scan Direct Dispatch Succinct SuccinctCost
variable {d B m t : ℕ}

def measuredAccess (r : Option ScanDigits.Access) : Meter ℕ :=
  ⟨(r.map ScanDigits.Access.value).getD 0,(r.map ScanDigits.Access.moves).getD 0⟩

def lenRead (bits : List Bool) (z : Option ℕ) (s : Side) : Meter ℕ :=
  match z with
  | none => ⟨0,0⟩
  | some i => measuredAccess (BookTape.readSignLength bits i s)

def refRead (bits : List Bool) (z : Option ℕ) (s : Side) (j : ℕ) : Meter ℕ :=
  match z with
  | none => ⟨0,0⟩
  | some i => measuredAccess (BookTape.readRef bits i s j)

@[simp] theorem lenRead_value (bits : List Bool) (z : Option ℕ) (s : Side) :
    (lenRead bits z s).value = lengthAt bits z s := by cases z <;> rfl

@[simp] theorem refRead_value (bits : List Bool) (z : Option ℕ) (s : Side) (j : ℕ) :
    (refRead bits z s j).value = numberAt bits z s j := by cases z <;> rfl

def BoundedPort (bits : List Bool) : Prop :=
  (∀ i s a, BookTape.readSignLength bits i s = some a → a.moves ≤ 2*bits.length) ∧
  (∀ i s j a, BookTape.readRef bits i s j = some a → a.moves ≤ 2*bits.length)

theorem boundedBook {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
    {D : Tape X l} {F : Book D} (P : Wire.Port F) : BoundedPort P.bits :=
  P.valid.symm ▸ (BookTape.book_tape_movements F).2

theorem lenRead_bound {bits : List Bool} (h : BoundedPort bits) (z : Option ℕ) (s : Side) :
    (lenRead bits z s).reads ≤ 2*bits.length := by
  cases z with
  | none => exact Nat.zero_le _
  | some i =>
    cases he : BookTape.readSignLength bits i s with
    | none => simp [lenRead,measuredAccess,he]
    | some a => simpa [lenRead,measuredAccess,he] using h.1 i s a he

theorem refRead_bound {bits : List Bool} (h : BoundedPort bits) (z : Option ℕ) (s : Side) (j : ℕ) :
    (refRead bits z s j).reads ≤ 2*bits.length := by
  cases z with
  | none => exact Nat.zero_le _
  | some i =>
    cases he : BookTape.readRef bits i s j with
    | none => simp [refRead,measuredAccess,he]
    | some a => simpa [refRead,measuredAccess,he] using h.2 i s j a he

def searchRead (a : ℕ → Meter ℕ) (v : ℕ) : ℕ → ℕ → Bool → ℕ → Meter Bool
  | _,0,b,u => ⟨b,u⟩
  | k,m+1,b,u =>
    let x := a k
    searchRead a v (k+1) m (b || decide (v = x.value)) (u+x.reads)

theorem searchRead_value (a : ℕ → Meter ℕ) (v k m : ℕ) (b : Bool) (u j : ℕ) :
    (searchRead a v k m b u).value = (findRef (fun i => (a i).value) v k m b j).value := by
  induction m generalizing k b u j with
  | zero => rfl
  | succ _ ih => exact ih _ _ _ _

theorem searchRead_bound (a : ℕ → Meter ℕ) (v k m : ℕ) (b : Bool) (u C : ℕ)
    (h : ∀ i, (a i).reads ≤ C) : (searchRead a v k m b u).reads ≤ u+m*C := by
  induction m generalizing k b u with
  | zero => simp [searchRead]
  | succ m ih =>
    rw [searchRead,Nat.succ_mul m C]
    have hb := h k
    exact (ih _ _ _).trans (by omega)

def disjointRead (a c : ℕ → Meter ℕ) (t : ℕ) : ℕ → ℕ → Bool → ℕ → Meter Bool
  | _,0,b,u => ⟨b,u⟩
  | k,m+1,b,u =>
    let x := a k
    let z := searchRead c x.value 0 t false (u+x.reads)
    disjointRead a c t (k+1) m (b && !z.value) z.reads

theorem disjointRead_value (a c : ℕ → Meter ℕ) (t k m : ℕ) (b : Bool) (u j : ℕ) :
    (disjointRead a c t k m b u).value =
      (validRows (fun i => (a i).value) (fun i => (c i).value) t k m b j).value := by
  induction m generalizing k b u j with
  | zero => rfl
  | succ m ih =>
    simp only [disjointRead,validRows]
    rw [ih _ _ _
      (findRef (fun i => (c i).value) (a k).value 0 t false (j+1)).reads,searchRead_value _ _ _ _ _ _ (j+1)]

theorem disjointRead_bound (a c : ℕ → Meter ℕ) (t k m : ℕ) (b : Bool) (u C : ℕ)
    (ha : ∀ i, (a i).reads ≤ C) (hc : ∀ i, (c i).reads ≤ C) :
    (disjointRead a c t k m b u).reads ≤ u+m*((t+1)*C) := by
  induction m generalizing k b u with
  | zero => simp [disjointRead]
  | succ m ih =>
    rw [disjointRead,Nat.succ_mul m ((t+1)*C)]
    have hz := searchRead_bound c (a k).value 0 t false (u+(a k).reads) C hc
    have hb := ha k
    exact (ih _ _ _).trans (by rw [Nat.succ_mul t C]; omega)

def countRead (a : ℕ → Meter ℕ) : ℕ → ℕ → ℕ → ℕ → Meter ℕ
  | c,_,0,u => ⟨c,u⟩
  | c,k,m+1,u =>
    let x := a k
    let z := searchRead a x.value (k+1) m false (u+x.reads)
    countRead a (if z.value then c else c+1) (k+1) m z.reads

theorem countRead_value (a : ℕ → Meter ℕ) (c k m u j : ℕ) :
    (countRead a c k m u).value = (counted (fun i => (a i).value) c k m j).value := by
  induction m generalizing c k u j with
  | zero => rfl
  | succ m ih =>
    simp only [countRead,counted]
    rw [ih _ _ _
      (findRef (fun i => (a i).value) (a k).value (k+1) m false (j+1)).reads,
      searchRead_value _ _ _ _ _ _ (j+1)]

theorem countRead_bound (a : ℕ → Meter ℕ) (c k m u C : ℕ) (h : ∀ i, (a i).reads ≤ C) :
    (countRead a c k m u).reads ≤ u+(m*m)*C := by
  induction m generalizing c k u with
  | zero => simp [countRead]
  | succ m ih =>
    rw [countRead]
    have hz := searchRead_bound a (a k).value (k+1) m false (u+(a k).reads) C h
    have ha := h k
    calc
      _ ≤ u+(a k).reads+m*C+(m*m)*C := (ih _ _ _).trans (Nat.add_le_add_right hz _)
      _ ≤ u+C+m*C+(m*m)*C := Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_left ha u) _) _
      _ ≤ u+((m+1)*(m+1))*C := by
        have he : u+((m+1)*(m+1))*C = (u+C+m*C+(m*m)*C)+m*C := by ring
        rw [he]
        exact Nat.le_add_right _ _

end Grid.Physical.Static.Run
