import Grid.ScanMonotone

/-! Compact addresses for the scan language. Values in State describe
what is being inspected. A frame stores only positions in the input.
Placement addresses remember the two original rows, even if a containing
loop later changes one of the colour registers. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)

variable {G : Type} [AddCommGroup G] [DecidableEq G]

abbrev Offset (X : Finset G) := ↥X × ↥X
abbrev Address (X : Finset G) (D : Finset (Term G)) :=
  Option (↥D ⊕ (Option ↥D × Option ↥D × Offset X))

structure Frame (X : Finset G) (D : Finset (Term G)) where
  a : Option ↥D
  b : Option ↥D
  t : Address X D
  u : Address X D
  x : Option ↥X
  z : Option (Offset X)

variable {X : Finset G} {D : Finset (Term G)}

def vector (z : Offset X) := z.1.val - z.2.val

def direct (d : Option ↥D) : Term G :=
  match d with
  | none => ⟨∅,∅⟩
  | some t => t.val

def lookup (a : Address X D) : Term G :=
  match a with
  | none => ⟨∅,∅⟩
  | some (.inl t) => t.val
  | some (.inr (i,j,z)) => ⟨shift (direct i).pos (vector z), shift (direct j).neg (vector z)⟩

def Frame.decode (r : Frame X D) : State G :=
  ⟨X,D,(fun | .a => direct r.a | .b => direct r.b | .t => lookup r.t | .u => lookup r.u),
    (r.x.map Subtype.val).getD 0,(r.z.map vector).getD 0⟩

def emptyFrame (X : Finset G) (D : Finset (Term G)) : Frame X D :=
  ⟨none,none,none,none,none,none⟩

theorem init_frame (X : Finset G) (D : Finset (Term G)) :
    (emptyFrame X D).decode = init X D := by
  simp only [Frame.decode,emptyFrame,init]
  congr 1
  funext i
  cases i <;> rfl

theorem vectors (X : Finset G) : univ.image (@vector G _ X) = displacements X := by
  ext z
  rw [mem_disp,mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,_,rfl⟩
    exact ⟨a,a.property,b,b.property,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),mem_univ _,rfl⟩

local instance addrEq : DecidableEq (Address X D) := by
  letI : DecidableEq (↥D ⊕ (Option ↥D × Option ↥D × Offset X)) := inferInstance
  unfold Address
  infer_instance
def rowsAt (r : Frame X D) : Source → Finset (Address X D)
  | .input => univ.image (fun i : ↥D => some (.inl i))
  | .proposed =>
    (univ.filter (fun z : Offset X => decide
      ((∃ t ∈ D, shift (direct r.a).pos (vector z) = t.pos) ∧
       (∃ t ∈ D, shift (direct r.b).neg (vector z) = t.neg)))).image
      (fun z => some (.inr (r.a,r.b,z)))

theorem lookup_rows (r : Frame X D) (s : Source) :
    (rowsAt r s).image lookup = s.eval r.decode := by
  cases s with
  | input =>
    ext u
    simp [rowsAt,image_image,Function.comp_def,lookup,Source.eval,Frame.decode]
  | proposed =>
    ext u
    simp only [rowsAt,image_image,Function.comp_def,lookup,Source.eval,State.proposal,
      State.A,State.B,Frame.decode,terms,mem_image,mem_filter,mem_univ,true_and,
      decide_eq_true_eq,mem_starts,occurs]
    constructor
    · rintro ⟨z,h,e⟩
      exact ⟨vector z,⟨(vectors X) ▸ mem_image_of_mem vector (mem_univ z),h⟩,e⟩
    · rintro ⟨z,⟨hz,h⟩,e⟩
      rw [← vectors X] at hz
      obtain ⟨a,_,rfl⟩ := mem_image.mp hz
      exact ⟨a,h,e⟩


theorem row_bound (r : Frame X D) (s : Source) :
    (rowsAt r s).card ≤ D.card + X.card^2 := by
  cases s with
  | input =>
    refine card_image_le.trans ?_
    simp
  | proposed =>
    refine card_image_le.trans ((card_filter_le ..).trans ?_)
    simp [Offset,pow_two]

abbrev Record (X : Finset G) (D : Finset (Term G)) :=
  Option ↥D × Option ↥D × Address X D × Address X D × Option ↥X × Option (Offset X)

def Frame.save (r : Frame X D) : Record X D := (r.a,r.b,r.t,r.u,r.x,r.z)

theorem save_injective : Function.Injective (Frame.save (X:=X) (D:=D)) := by
  rintro ⟨a,b,c,d,e,f⟩ ⟨a',b',c',d',e',f'⟩ h
  simp [Frame.save] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

theorem address_size (X : Finset G) (D : Finset (Term G)) :
    Fintype.card (Address X D) = D.card + (D.card+1)*((D.card+1)*(X.card*X.card)) + 1 := by
  simp [Address,Offset,Fintype.card_sum]

def scale (X : Finset G) (D : Finset (Term G)) := X.card + D.card + 2

theorem address_bound (X : Finset G) (D : Finset (Term G)) :
    Fintype.card (Address X D) ≤ scale X D ^ 5 := by
  rw [address_size]
  let n := scale X D
  have hn : D.card+1 ≤ n := by simp only [n,scale]; omega
  have hx : X.card ≤ n := by simp only [n,scale]; omega
  have h := Nat.mul_le_mul hn (Nat.mul_le_mul hn (Nat.mul_le_mul hx hx))
  have hi : n ≤ n^4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < n) (show 1 ≤ 4 by decide)
  have he : n^4 * 2 ≤ n^5 := by rw [pow_succ n 4]; exact Nat.mul_le_mul_left _ (by simp only [n,scale]; omega)
  rw [show n*(n*(n*n)) = n^4 by ring] at h
  change _ ≤ n^5
  omega


theorem record_bound (X : Finset G) (D : Finset (Term G)) :
    Fintype.card (Record X D) ≤ scale X D ^ 15 := by
  let n := scale X D
  have hn : D.card+1 ≤ n := by simp only [n,scale]; omega
  have hx : X.card+1 ≤ n := by simp only [n,scale]; omega
  have hz : X.card*X.card+1 ≤ n^2 := by
    have := Nat.mul_le_mul hx hx
    rw [pow_two]
    simp only [Nat.succ_mul,Nat.mul_succ] at this
    omega
  have ha := address_bound X D
  unfold Record
  simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_coe]
  simp only [Address,Fintype.card_option] at ha
  exact (Nat.mul_le_mul hn (Nat.mul_le_mul hn (Nat.mul_le_mul ha
    (Nat.mul_le_mul ha (Nat.mul_le_mul hx hz))))).trans (by simp only [n]; exact le_of_eq (by ring))

theorem inject_into {α : Type} [Fintype α] {β : Type} {N : ℕ} (f : β → α)
    (hf : Function.Injective f) (hn : Fintype.card α ≤ N) :
    ∃ pack : β → Fin N, Function.Injective pack := by
  let e := Fintype.equivFin α
  have h : Function.Injective (Fin.castLE hn) := fun _ _ he => Fin.ext (congrArg (@Fin.val N) he)
  exact ⟨_,h.comp (e.injective.comp hf)⟩

theorem frame_bits (X : Finset G) (D : Finset (Term G)) :
    ∃ pack : Frame X D → Fin (2 ^ (15 * (scale X D).size)), Function.Injective pack := by
  have hb : Fintype.card (Record X D) ≤ 2 ^ (15 * (scale X D).size) := by
    rw [mul_comm, pow_mul]
    exact (record_bound X D).trans (Nat.pow_le_pow_left (Nat.lt_size_self _).le _)
  exact inject_into _ save_injective hb

end Grid.Scan
