import Grid.PhysicalCursor
import Grid.ScanDigitsInput

/-! A raw occurrence frame has a concrete fifteen-word representation.
Zero is the absent pointer. The two projections of a placed term always
refer to the original input rows. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

def ptr (x : Option (RawIndex l)) : ℕ :=
  match x with | none => 0 | some i => i.val.val+1

def posOf (d : Tape X l) (x : Option ↥X) : ℕ :=
  match x with | none => 0 | some i => (locate d i).val.val+1

theorem ptr_inj : Function.Injective (@ptr ι _ B l) := by
  intro i j h
  cases i <;> cases j <;> simp [ptr,Subtype.ext_iff,Fin.ext_iff] at h ⊢
  exact h

theorem pos_inj (d : Tape X l) : Function.Injective (posOf d) := by
  intro i j h
  cases i <;> cases j <;> simp [posOf] at h ⊢
  rename_i a b
  exact (locate d a).property.symm.trans
    ((congrArg d.cell (Fin.ext h)).trans (locate d b).property)

def offCode (d : Tape X l) (z : Option (Offset X)) :=
  [posOf d (z.map Prod.fst),posOf d (z.map Prod.snd)]

def refCode (d : Tape X l) : Ref X l → List ℕ
  | none => [0,0,0,0,0]
  | some (.inl i) => [1,ptr (some i),0,0,0]
  | some (.inr (i,j,z)) => [2,ptr i,ptr j] ++ offCode d (some z)

theorem off_inj (d : Tape X l) : Function.Injective (offCode d) := by
  rintro (_|⟨a,b⟩) (_|⟨c,e⟩) h <;> simp [offCode,(pos_inj d).eq_iff] at h ⊢
  exact h

theorem ref_inj (d : Tape X l) : Function.Injective (refCode d) := by
  rintro (_|⟨i|⟨i,j,z⟩⟩) (_|⟨k|⟨k,m,v⟩⟩) h <;>
    simp [refCode,(off_inj d).eq_iff,ptr_inj.eq_iff] at h ⊢ <;> exact h

theorem ref_length (d : Tape X l) (i : Ref X l) : (refCode d i).length = 5 := by
  rcases i with _|⟨i|⟨i,j,z⟩⟩ <;> rfl

def addressWords (d : Tape X l) (r : Reg X l) :=
  ptr r.a :: ptr r.b :: (refCode d r.t ++ (refCode d r.u ++ (posOf d r.x :: offCode d r.z)))

theorem words_length (d : Tape X l) (r : Reg X l) : (addressWords d r).length = 15 := by
  simp [addressWords,ref_length,offCode]

theorem words_inj (d : Tape X l) : Function.Injective (addressWords d) := by
  rintro ⟨a,b,t,u,x,z⟩ ⟨a',b',t',u',x',z'⟩ h
  simp only [addressWords,List.cons.injEq,ptr_inj.eq_iff] at h
  obtain ⟨rfl,rfl,h⟩ := h
  obtain ⟨ht,h⟩ := List.append_inj h ((ref_length d t).trans (ref_length d t').symm)
  obtain ⟨hu,h⟩ := List.append_inj h ((ref_length d u).trans (ref_length d u').symm)
  simp only [List.cons.injEq,(pos_inj d).eq_iff,(off_inj d).eq_iff] at h
  rw [ref_inj d ht,ref_inj d hu,h.1,h.2]

end Grid.Scan
