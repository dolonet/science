import Grid.PhysicalFrame

/-! A concatenated fixed-width bit layout with a left inverse on every
valid frame, including empty listings and the all-unit screen. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

theorem ptr_bound (d : Tape X l) (i : Option (RawIndex l)) : ptr i ≤ B := by
  cases i with
  | none => exact Nat.zero_le _
  | some i => exact Nat.le_trans i.val.isLt d.listing.terms

theorem pos_bound (d : Tape X l) (x : Option ↥X) : posOf d x ≤ B := by
  cases x with
  | none => exact Nat.zero_le _
  | some x => exact Nat.le_trans (locate d x).val.isLt d.listing.cells

theorem ref_bound (d : Tape X l) (i : Ref X l) : ∀ a ∈ refCode d i, a ≤ B+2 := by
  have hp (x : Option ↥X) := (pos_bound d x).trans (Nat.le_add_right B 2)
  have hq (j : Option (RawIndex l)) := (ptr_bound d j).trans (Nat.le_add_right B 2)
  rcases i with _|⟨t|⟨s,t,z⟩⟩ <;> simp [refCode,offCode,hp,hq]

theorem words_bound (d : Tape X l) (r : Reg X l) :
    ∀ a ∈ addressWords d r, a ≤ B+2 := by
  have hp (x : Option ↥X) := (pos_bound d x).trans (Nat.le_add_right B 2)
  have hq (j : Option (RawIndex l)) := (ptr_bound d j).trans (Nat.le_add_right B 2)
  simp [addressWords,offCode,List.forall_mem_append,hp,hq,ref_bound]
  intro a ha
  rcases ha with h|h|rfl|rfl|rfl
  · exact ref_bound d _ a h
  · exact ref_bound d _ a h
  all_goals exact hp _

def bitsOf (w : ℕ) (xs : List ℕ) : List Bool :=
  (xs.map (ScanDigits.encode w)).join

def readWords (w : ℕ) (bits : List Bool) : ℕ → List ℕ
  | 0 => []
  | k+1 => ScanDigits.decode (bits.take w) :: readWords w (bits.drop w) k

theorem roundtrip (w : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x < 2 ^ w) :
    readWords w (bitsOf w xs) xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh := ScanDigits.decode_encode (h x (by simp))
    have ht := ih (fun y hy => h y (by simp [hy]))
    have q (ys : List Bool) : (ScanDigits.encode w x ++ ys).take w = ScanDigits.encode w x ∧
        (ScanDigits.encode w x ++ ys).drop w = ys := by
      exact ⟨by simpa using List.take_left (ScanDigits.encode w x) ys,
        by simpa using List.drop_left (ScanDigits.encode w x) ys⟩
    rw [List.length_cons,readWords]
    change ScanDigits.decode ((ScanDigits.encode w x ++ bitsOf w xs).take w) ::
      readWords w ((ScanDigits.encode w x ++ bitsOf w xs).drop w) xs.length = _
    rw [(q _).1,(q _).2,hh,ht]

def frameBits (d : Tape X l) (r : Reg X l) :=
  bitsOf (B+2).size (addressWords d r)

theorem frame_layout (d : Tape X l) (r : Reg X l) :
    (frameBits d r).length = 15*(B+2).size ∧
      readWords (B+2).size (frameBits d r) 15 = addressWords d r := by
  constructor
  · rw [frameBits,bitsOf,ScanDigits.join_length_uniform _ (B+2).size,List.length_map,words_length]
    intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact ScanDigits.encode_length _ _
  · rw [← words_length d r]
    exact roundtrip _ _ (fun x hx => (words_bound d r x hx).trans_lt (Nat.lt_size_self _))

theorem frame_inj (d : Tape X l) : Function.Injective (frameBits d) := by
  intro r s h
  apply words_inj d
  rw [← (frame_layout d r).2,← (frame_layout d s).2,h]

end Grid.Scan
