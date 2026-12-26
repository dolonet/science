import Grid.FetchLedger

/-! Numeric register frames. No inversion of the cell listing is
required for saving a frame or for carrying a path cursor. -/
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

def addressWord {m : ℕ} : Option (Fin m) → ℕ
  | none => 0
  | some i => i.val+1

def pairWords (z : Option (Pair X)) :=
  [addressWord (z.map Prod.fst),addressWord (z.map Prod.snd)]

def linkWords : Link X l → List ℕ
  | none => [0,0,0,0,0]
  | some (.inl i) => [1,ptr (some i),0,0,0]
  | some (.inr (i,j,z)) => [2,ptr i,ptr j] ++ pairWords (X:=X) (some z)

def save (r : State X l) := ptr r.a :: ptr r.b ::
  (linkWords r.t ++ (linkWords r.u ++ (addressWord r.x :: pairWords (X:=X) r.z)))

theorem save_eq (D : Tape X l) (r : State X l) :
    save r = addressWords D (restore D r) := by
  have ha (j : Fin X.card) : (Scan.locate D (D.cell j)).val = j :=
    D.complete.1 (Scan.locate D (D.cell j)).property
  have hz (z : Option (Pair X)) : pairWords (X:=X) z = offCode D (z.map (interpret D)) := by
    rcases z with _|⟨a,c⟩ <;> simp [pairWords,addressWord,offCode,posOf,interpret,ha]
  have hl (u : Link X l) : linkWords u = refCode D (view D u) := by
    rcases u with _|⟨a|⟨a,c,z⟩⟩ <;> simp only [linkWords,refCode,view,hz]; rfl
  simp only [save,addressWords,restore,hl,hz]
  cases r.x <;> simp [addressWord,posOf,ha]

def stateBits (r : State X l) := bitsOf (B+2).size (save r)

theorem state_layout (D : Tape X l) (r : State X l) :
    (stateBits r).length = 15*(B+2).size ∧
      readWords (B+2).size (stateBits r) 15 = save r := by
  rw [stateBits,save_eq D]
  exact frame_layout D _

def cursorWords : WalkRegisters X → List ℕ
  | .inl a => [a.val,0,0,0]
  | .inr (a,c,t,b) => [3+b.toNat,a.val,c.val,t.val]

theorem cursor_inj : Function.Injective (cursorWords (X:=X)) := by
  rintro (a|⟨a,c,t,(_|_)⟩) (v|⟨v,u,w,(_|_)⟩) h <;>
    simp [cursorWords,Fin.ext_iff] at h ⊢ <;> omega

def cursorBits (B : ℕ) (s : WalkRegisters X) :=
  bitsOf (4*B+7).size (cursorWords (X:=X) s)

theorem cursor_layout (D : Tape X l) (s : WalkRegisters X) :
    (cursorBits (X:=X) B s).length = 4*(4*B+7).size ∧
      readWords (4*B+7).size (cursorBits (X:=X) B s) 4 = cursorWords (X:=X) s := by
  have hc := D.listing.cells
  have hw : (cursorWords (X:=X) s).length = 4 := by rcases s with _|⟨_,_,_,_⟩ <;> rfl
  constructor
  · rw [cursorBits,bitsOf,ScanDigits.join_length_uniform _ (4*B+7).size,List.length_map,hw]
    intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact ScanDigits.encode_length _ _
  · have hin : ∀ x ∈ cursorWords (X:=X) s, x < 2^(4*B+7).size := by
      intro x hx
      apply Nat.lt_of_le_of_lt _ (Nat.lt_size_self _)
      rcases s with a|⟨a,c,t,(_|_)⟩ <;> simp [cursorWords] at hx <;>
        omega
    simpa only [hw] using roundtrip (4*B+7).size _ hin
end Grid.Physical.Fetch
