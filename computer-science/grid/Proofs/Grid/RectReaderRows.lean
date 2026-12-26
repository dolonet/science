import Grid.RectReaderFields

/-! Stream the signed lists. The parsed lengths and reference indices
are checked as they arrive. Lists of cells and terms are proof
witnesses only. -/
namespace Grid.RectReader
open ScanDigits BookTape

def refsRead (w m : ℕ) : ℕ → List Bool → Option (List Bool)
  | 0,s => some s
  | k+1,s => do
    let (a,t) ← fixedField w s
    if a < m then refsRead w m k t else none

theorem refsRead_exact {w m : ℕ} (hm : m ≤ 2^w) (k : ℕ) (bits rest : List Bool) :
    refsRead w m k bits = some rest ↔
    ∃ a : List (Fin m), a.length = k ∧ bits = references w a ++ rest := by
  induction k generalizing bits with
  | zero =>
    constructor
    · intro h
      exact ⟨[],rfl,Option.some.inj h⟩
    · rintro ⟨a,ha,hs⟩
      cases a with
      | nil => simp only [references,List.map_nil,List.join_nil,List.nil_append] at hs
               rw [hs]; rfl
      | cons a t => simp at ha
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨⟨a,s⟩,ha,h⟩ := Option.bind_eq_some.mp h
      dsimp only at h
      by_cases hv : a < m
      · rw [if_pos hv] at h
        obtain ⟨t,ht,he⟩ := (ih s).mp h
        obtain ⟨_,rfl⟩ := (fixedField_exact w bits a s).mp ha
        exact ⟨⟨a,hv⟩::t,by simp [ht],by simp [references,he,List.append_assoc]⟩
      · simp [hv] at h
    · rintro ⟨a,ha,rfl⟩
      cases a with
      | nil => simp at ha
      | cons v t =>
        have ht : t.length = k := by simpa using ha
        have hs : refsRead w m k (references w t ++ rest) = some rest :=
          (ih _).mpr ⟨t,ht,rfl⟩
        have hf := (fixedField_exact w (encode w v.val ++ (references w t ++ rest)) v.val _).mpr
          ⟨v.isLt.trans_le hm,rfl⟩
        have he : references w (v::t) ++ rest =
            encode w v.val ++ (references w t ++ rest) := by
          simp only [references,List.map_cons,List.join_cons,List.append_assoc]
        rw [he,refsRead]
        simpa only [Bind.bind,Option.bind,hf,if_pos v.isLt] using hs

def refsWidth (B : ℕ) := CircuitRun.binarySize (B+2)

@[simp] theorem refsWidth_eq (B : ℕ) : refsWidth B = referenceWidth B := by
  simp [refsWidth,referenceWidth]

def sideRead (B m : ℕ) (tag : Bool) (bits : List Bool) : Option (ℕ × List Bool) := do
  let bits ← takeTag tag bits
  let (k,bits) ← fixedField (refsWidth B) bits
  if k ≤ B then
    let bits ← refsRead (refsWidth B) m k bits
    some (k,bits)
  else none

theorem sideRead_exact {B m : ℕ} (hm : m ≤ B) (tag : Bool) (bits : List Bool)
    (k : ℕ) (rest : List Bool) : sideRead B m tag bits = some (k,rest) ↔
    ∃ a : List (Fin m), a.length = k ∧ k ≤ B ∧ bits = sideBits (referenceWidth B) tag a ++ rest := by
  have hw : B < 2 ^ referenceWidth B :=
    (Nat.le_add_right B 2).trans_lt (Nat.lt_size_self (B+2))
  have hm' := hm.trans hw.le
  constructor
  · intro h
    unfold sideRead at h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨a,t⟩,ht,h⟩ := Option.bind_eq_some.mp h
    dsimp only at h
    by_cases ha : a ≤ B
    · rw [if_pos ha] at h
      obtain ⟨tail,he,h⟩ := Option.bind_eq_some.mp h
      have hk : a = k ∧ tail = rest := by simpa using h
      obtain ⟨rfl,rfl⟩ := hk
      rw [refsWidth_eq] at he ht
      obtain ⟨xs,hx,rfl⟩ := (refsRead_exact hm' a t tail).mp he
      obtain ⟨_,rfl⟩ := (fixedField_exact _ s a _).mp ht
      obtain rfl := (takeTag_exact tag bits _).mp hs
      refine ⟨xs,hx,ha,?_⟩
      simp only [sideBits,hx,List.cons_append,List.append_assoc]
    · simp [ha] at h
  · rintro ⟨a,rfl,ha,rfl⟩
    have he := (refsRead_exact hm' a.length (references (referenceWidth B) a ++ rest) rest).mpr
      ⟨a,rfl,rfl⟩
    have hf := (fixedField_exact (referenceWidth B)
      (encode (referenceWidth B) a.length ++ (references (referenceWidth B) a ++ rest)) a.length _).mpr
        ⟨ha.trans_lt hw,rfl⟩
    simp only [sideRead,sideBits,List.cons_append,List.append_assoc,refsWidth_eq,
      (takeTag_exact tag _ _).mpr rfl,Bind.bind,Option.bind,hf,if_pos ha,he]

def rowRead (B m : ℕ) (allow : ℕ → ℕ → Bool) (bits : List Bool) : Option (List Bool) := do
  let bits ← takeTag true bits
  let (p,bits) ← sideRead B m false bits
  let (q,bits) ← sideRead B m true bits
  if allow p q then some bits else none

def RowOK {m : ℕ} (B : ℕ) (allow : ℕ → ℕ → Bool) (r : RawRow m) : Prop :=
  r.1.length ≤ B ∧ r.2.length ≤ B ∧ allow r.1.length r.2.length = true

theorem rowRead_exact {B m : ℕ} (hm : m ≤ B) (allow : ℕ → ℕ → Bool) (bits tail : List Bool) :
    rowRead B m allow bits = some tail ↔
    ∃ r : RawRow m, RowOK B allow r ∧ bits = BookTape.rowBits (referenceWidth B) r ++ tail := by
  constructor
  · intro h
    unfold rowRead at h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨p,t⟩,hp,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨q,u⟩,hq,h⟩ := Option.bind_eq_some.mp h
    dsimp only at h
    by_cases ha : allow p q = true
    · rw [if_pos ha,Option.some.injEq] at h
      subst u
      obtain ⟨a,rfl,hpa,rfl⟩ := (sideRead_exact hm false s p t).mp hp
      obtain ⟨b,rfl,hqb,rfl⟩ := (sideRead_exact hm true t q tail).mp hq
      obtain rfl := (takeTag_exact true bits _).mp hs
      exact ⟨(a,b),⟨hpa,hqb,ha⟩,by simp [BookTape.rowBits,List.append_assoc]⟩
    · simp [ha] at h
  · rintro ⟨⟨a,b⟩,⟨ha,hb,hp⟩,rfl⟩
    have he := (sideRead_exact hm false
      (sideBits (referenceWidth B) false a ++ (sideBits (referenceWidth B) true b ++ tail)) _ _).mpr
        ⟨a,rfl,ha,rfl⟩
    have hf := (sideRead_exact hm true (sideBits (referenceWidth B) true b ++ tail) _ _).mpr
      ⟨b,rfl,hb,rfl⟩
    simp only [rowRead,BookTape.rowBits,List.cons_append,List.append_assoc,
      (takeTag_exact true _ _).mpr rfl,Bind.bind,Option.bind,he,hf,if_pos hp]

def rowsRead (B m : ℕ) (allow : ℕ → ℕ → Bool) : ℕ → List Bool → Option (List Bool)
  | 0,bits => some bits
  | t+1,bits =>
    match rowRead B m allow bits with
    | none => none
    | some rest => rowsRead B m allow t rest

theorem rowsRead_exact {B m : ℕ} (hm : m ≤ B) (allow : ℕ → ℕ → Bool) (k : ℕ)
    (bits tail : List Bool) : rowsRead B m allow k bits = some tail ↔
    ∃ rs : List (RawRow m), rs.length = k ∧ (∀ r ∈ rs, RowOK B allow r) ∧
      bits = rowTape (referenceWidth B) rs ++ tail := by
  induction k generalizing bits with
  | zero =>
    constructor
    · intro h
      exact ⟨[],rfl,by simp,Option.some.inj h⟩
    · rintro ⟨rs,hr,_,rfl⟩
      have hr' := List.length_eq_zero.mp hr
      subst rs
      rfl
  | succ k ih =>
    constructor
    · intro h
      rw [rowsRead] at h
      cases hread : rowRead B m allow bits with
      | none => simp [hread] at h
      | some rest =>
        rw [hread] at h
        obtain ⟨r,hr,rfl⟩ := (rowRead_exact hm allow bits rest).mp hread
        obtain ⟨rs,hk,hrs,rfl⟩ := (ih rest).mp h
        refine ⟨r::rs,by simp [hk],?_,by simp [List.append_assoc]⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hr
        · exact hrs a ha
    · rintro ⟨rs,hk,hrs,rfl⟩
      cases rs with
      | nil => simp at hk
      | cons r rs =>
        have h₁ := (rowRead_exact hm allow
          (BookTape.rowBits (referenceWidth B) r ++ (rowTape (referenceWidth B) rs ++ tail)) _).mpr
            ⟨r,hrs r (by simp),rfl⟩
        rw [rowTape_cons,List.append_assoc,rowsRead,h₁]
        exact (ih _).mpr ⟨rs,by simpa using hk,fun r h => hrs r (by simp [h]),rfl⟩

end Grid.RectReader
