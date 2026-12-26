import Grid.BookTapeRead
import Grid.CircuitRunSize

/-! Strict fields for the rectangular BookTape reader. The executable
returns a read-only suffix and rejects truncated fields. -/
namespace Grid.RectReader
open ScanDigits BookTape

def unaryField : List Bool → ℕ → Option (ℕ × List Bool)
  | [],_ => none
  | false::tail,n => some (n,tail)
  | true::tail,n => unaryField tail (n+1)

theorem unaryField_write (k n : ℕ) (rest : List Bool) :
    unaryField (unary k ++ rest) n = some (n+k,rest) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [unary,List.replicate_succ,List.cons_append,unaryField]
    change unaryField (unary k ++ rest) (n+1) = _
    rw [ih,show n+1+k=n+(k+1) by omega]

theorem unaryField_read {bits rest : List Bool} {n a : ℕ}
    (h : unaryField bits n = some (a,rest)) :
    ∃ k, a = n+k ∧ bits = unary k ++ rest := by
  induction bits generalizing n with
  | nil => simp [unaryField] at h
  | cons b tail ih =>
    cases b
    · obtain ⟨rfl,rfl⟩ : n = a ∧ tail = rest := by simpa [unaryField] using h
      exact ⟨0,rfl,rfl⟩
    · obtain ⟨k,hk,ht⟩ := ih (n:=n+1) h
      refine ⟨k+1,by omega,?_⟩
      simpa only [unary,List.replicate_succ,List.cons_append] using congrArg (true::·) ht

theorem unaryField_exact (bits : List Bool) (a : ℕ) (rest : List Bool) :
    unaryField bits 0 = some (a,rest) ↔ bits = unary a ++ rest := by
  constructor
  · intro h
    obtain ⟨k,rfl,hk⟩ := unaryField_read h
    simpa using hk
  · rintro rfl
    simpa using unaryField_write a 0 rest

def headersRead (bits : List Bool) : Option (Layout × List Bool) := do
  let (B,s) ← unaryField bits 0
  let (t,s) ← unaryField s 0
  let (d,s) ← unaryField s 0
  let (m,s) ← unaryField s 0
  let (w,s) ← unaryField s 0
  some (⟨B,t,d,m,w⟩,s)

theorem headersRead_exact (bits : List Bool) (h : Layout) (rest : List Bool) :
    headersRead bits = some (h,rest) ↔
    bits = headers h.bound h.terms h.dimension h.cells h.digitWidth ++ rest := by
  obtain ⟨B,t,d,m,w⟩ := h
  constructor
  · intro h
    unfold headersRead at h
    obtain ⟨⟨b,s⟩,h₁,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨a,s'⟩,h₂,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨i,s''⟩,h₃,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨j,s₄⟩,h₄,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨k,s₅⟩,h₅,h⟩ := Option.bind_eq_some.mp h
    dsimp only at h
    simp only [Option.some.injEq,Prod.mk.injEq,Layout.mk.injEq] at h
    rcases h with ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    simp only [unaryField_exact] at h₁ h₂ h₃ h₄ h₅
    simp only [h₁,h₂,h₃,h₄,h₅,headers,header,List.append_assoc]
  · rintro rfl
    simp only [headersRead,headers,header,List.append_assoc,unaryField_write,zero_add,
      Bind.bind,Option.bind]

private theorem decode_append_bit (s : List Bool) (b : Bool) :
    decode (s ++ [b]) = 2*decode s+b.toNat := by
  simp [decode,List.foldl_append,shiftBit]

theorem word_roundtrip (s : List Bool) :
    encode s.length (decode s) = s ∧ decode s < 2 ^ s.length := by
  induction s using List.reverseRecOn with
  | nil => simp [encode,decode]
  | append_singleton s b ih =>
    rw [List.length_append,show [b].length = 1 from rfl,decode_append_bit,pow_succ]
    constructor
    · unfold encode
      have hb : b.toNat ≤ 1 := by cases b <;> decide
      have he : (2*decode s+b.toNat)/2 = decode s := by omega
      have hp : (2*decode s+b.toNat)%2 = b.toNat := by omega
      rw [he,hp,ih.1]
      cases b <;> rfl
    · have hb : b.toNat ≤ 1 := by cases b <;> decide
      omega

def fixedField (w : ℕ) (bits : List Bool) : Option (ℕ × List Bool) :=
  let r := (⟨bits,0⟩ : Cursor).read w 0
  if r.2.position = w then some (r.1,r.2.unread) else none

theorem fixedField_exact (w : ℕ) (bits : List Bool) (n : ℕ) (rest : List Bool) :
    fixedField w bits = some (n,rest) ↔ n < 2^w ∧ bits = encode w n ++ rest := by
  dsimp only [fixedField]
  rw [(Cursor.read_spec w ⟨bits,0⟩ 0).1,(Cursor.read_spec w ⟨bits,0⟩ 0).2]
  simp only [(Cursor.skip_spec w ⟨bits,0⟩).1,(Cursor.skip_spec w ⟨bits,0⟩).2,zero_add,
    min_eq_left_iff,Option.some.injEq,Prod.mk.injEq]
  constructor
  · intro h
    by_cases hw : w ≤ bits.length
    · rw [if_pos hw,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have ht : (bits.take w).length = w := by simp [hw]
      obtain ⟨he,hb⟩ := word_roundtrip (bits.take w)
      rw [ht] at he hb
      exact ⟨hb,he.symm ▸ (List.take_append_drop w bits).symm⟩
    · rw [if_neg hw] at h
      contradiction
  · rintro ⟨hn,rfl⟩
    have hlen : w ≤ (encode w n ++ rest).length := by simp
    rw [if_pos hlen]
    have ht := List.take_left (encode w n) rest
    have hd := List.drop_left (encode w n) rest
    rw [encode_length] at ht hd
    rw [ht,hd]
    exact congrArg (fun x => some (x,rest)) (decode_encode hn)

def skipFixed (k : ℕ) (bits : List Bool) : Option (List Bool) :=
  let c := (⟨bits,0⟩ : Cursor).skip k
  if c.position = k then some c.unread else none

theorem skipFixed_exact (k : ℕ) (bits rest : List Bool) :
    skipFixed k bits = some rest ↔ ∃ chunk : List Bool, chunk.length = k ∧ bits = chunk ++ rest := by
  simp only [skipFixed,(Cursor.skip_spec k ⟨bits,0⟩).1,(Cursor.skip_spec k ⟨bits,0⟩).2,
    zero_add,min_eq_left_iff]
  constructor
  · by_cases h : k ≤ bits.length
    · rw [if_pos h,Option.some.injEq]
      rintro rfl
      exact ⟨bits.take k,by simp [h],(List.take_append_drop k bits).symm⟩
    · simp [h]
  · rintro ⟨a,ha,rfl⟩
    rw [← ha,List.drop_left]
    simp

def takeTag (tag : Bool) : List Bool → Option (List Bool)
  | [] => none
  | b::s => if tag = b then some s else none

@[simp] theorem takeTag_exact (tag : Bool) (bits rest : List Bool) :
    takeTag tag bits = some rest ↔ bits = tag::rest := by
  cases bits with
  | nil => simp [takeTag]
  | cons b s =>
    by_cases h : tag=b
    · subst b; simp [takeTag]
    · simp [takeTag,h,Ne.symm h]

end Grid.RectReader
