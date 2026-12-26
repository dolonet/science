import Grid.DispatchClock

/-! A separately framed stack block with a fixed maximum number of
tagged words. The stream head belongs to the read-only input. -/
namespace Grid.Physical.Dispatch
open Finset Succinct SuccinctCost Scan
variable {B i j k m : ℕ} {α : Type}

def markWord : Mark B → ℕ
  | .neg => 0
  | .left w => 1+w.toNat
  | .right w a => 3+2*w.toNat+a.toNat
  | .tick w a t => 7+4*t.val+2*w.toNat+a.toNat

theorem mark_bound (v : Mark B) : markWord v ≤ 4*B+7 := by
  cases v with
  | neg => exact Nat.zero_le _
  | left w => cases w <;> simp [markWord]
  | right w a => cases w <;> cases a <;> simp [markWord]
  | tick w a t => cases w <;> cases a <;> simp [markWord] <;> omega

theorem mark_injective : Function.Injective (markWord (B:=B)) := by
  intro a b h
  rcases a with _|(_|_)|⟨(_|_),(_|_)⟩|⟨(_|_),(_|_),i⟩ <;>
    rcases b with _|(_|_)|⟨(_|_),(_|_)⟩|⟨(_|_),(_|_),j⟩ <;>
    simp [markWord,Fin.ext_iff] at h ⊢ <;> omega

def words : Control B → List ℕ
  | .enter r => 0 :: r.map markWord
  | .ret r x => (1+x.toNat) :: r.map markWord

theorem words_length (v : Control B) : (words v).length = depth v+1 := by
  cases v <;> simp [words,depth]

theorem words_bounded (v : Control B) : ∀ a ∈ words v, a ≤ 4*B+7 := by
  have hh (r : Stack B) : ∀ a ∈ r.map markWord, a ≤ 4*B+7 := by
    intro a ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    exact mark_bound _
  cases v with
  | enter r => simp only [words,List.forall_mem_cons]; exact ⟨Nat.zero_le _,hh r⟩
  | ret r x =>
    simp only [words,List.forall_mem_cons]
    exact ⟨by cases x <;> simp,hh r⟩

def pack (v : Control B) := bitsOf (4*B+7).size (words v)

theorem pack_spec (v : Control B) :
    (pack v).length = (depth v+1)*(4*B+7).size ∧
    readWords (4*B+7).size (pack v) (depth v+1) = words v := by
  constructor
  · rw [pack,bitsOf,ScanDigits.join_length_uniform _ (4*B+7).size,List.length_map,words_length]
    intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact ScanDigits.encode_length _ _
  · rw [← words_length]
    exact roundtrip _ _ (fun x hx => (words_bounded v x hx).trans_lt (Nat.lt_size_self _))

theorem words_injective : Function.Injective (words (B:=B)) := by
  have hh : Function.Injective (List.map (markWord (B:=B))) := List.map_injective_iff.mpr mark_injective
  rintro (r|⟨r,(_|_)⟩) (s|⟨s,(_|_)⟩) h <;> simp [words,hh.eq_iff] at h ⊢ <;> exact h

theorem pack_injective : Function.Injective (pack (B:=B)) := by
  intro a b h
  have he := (pack_spec a).1.symm.trans ((congrArg List.length h).trans (pack_spec b).1)
  have hl := Nat.eq_of_mul_eq_mul_right (Nat.size_pos.mpr (by omega : 0 < 4*B+7)) he
  apply words_injective
  rw [← (pack_spec a).2,h,hl,(pack_spec b).2]

end Grid.Physical.Dispatch
