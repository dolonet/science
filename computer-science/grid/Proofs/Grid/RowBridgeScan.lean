import Grid.RowBridgeTerm

/-! Framing the signed stream one bit at a time. This parser never
keeps a list of rows. A completed term is passed directly to a caller
that can count rows or write the next term to an external bit sink. -/
namespace Grid.RowBridge
open Grid.ScanDigits Grid.Complexity.Stream

inductive Phase
  | tag
  | sign
  | digits (pos : Bool) (remaining value : ℕ)

inductive Body (σ : Type)
  | done (phase : Phase) (reversed : RawTerm) (sink : σ)
  | bad

abbrev Consume (σ : Type) := σ → RawTerm → σ

def startBody {σ : Type} (out : σ) : Body σ := .done .tag [] out

def pushAddress {σ : Type} (n : ℕ) (pos : Bool) (v : ℕ) (t : RawTerm) (out : σ) : Body σ :=
  if v < n ∧ t.length < 3 then .done .tag ((pos,v)::t) out else .bad

def bodyBit {σ : Type} (use : Consume σ) (n w : ℕ) : Body σ → Bool → Body σ
  | .bad, _ => .bad
  | .done .tag t out, false => startBody (use out t.reverse)
  | .done .tag t out, true => .done .sign t out
  | .done .sign t out, s =>
    match w with
    | 0 => pushAddress n s 0 t out
    | j+1 => .done (.digits s j 0) t out
  | .done (.digits pos 0 v) t out, b => pushAddress n pos (shiftBit v b) t out
  | .done (.digits pos (j+1) v) t out, b =>
    .done (.digits pos j (shiftBit v b)) t out

def finishBody {σ : Type} : Body σ → Option σ
  | .done .tag [] out => some out
  | _ => none

theorem digits_spec {σ : Type} (use : Consume σ) (n w : ℕ) (a : Bool) (v : ℕ)
    (b : Bool) (bs : List Bool) (pending : RawTerm) (out : σ) :
    (b::bs).foldl (bodyBit use n w) (.done (.digits a bs.length v) pending out) =
      pushAddress n a ((b::bs).foldl shiftBit v) pending out := by
  induction bs generalizing b v with
  | nil => rfl
  | cons c _ ih => exact ih (shiftBit v b) c

theorem literal_spec {σ : Type} (use : Consume σ) (n w : ℕ) (a : Bool) (v : ℕ)
    (pending : RawTerm) (out : σ) (hv : v < 2^w) :
    (literalBits w (a,v)).foldl (bodyBit use n w) (.done .tag pending out) =
      pushAddress n a v pending out := by
  change (true::a::encode w v).foldl _ _ = _
  cases w with
  | zero =>
    have hz : v = 0 := by simpa using hv
    subst v
    rfl
  | succ w =>
    cases h : encode (w+1) v with
    | nil =>
      have he := encode_length (w+1) v
      simp [h] at he
    | cons b bs =>
      have hlen : bs.length = w := by
        have he := encode_length (w+1) v
        simpa [h] using he
      have hh := digits_spec use n (w+1) a 0 b bs pending out
      rw [hlen] at hh
      have hdec : (b::bs).foldl shiftBit 0 = v := by
        rw [← h]
        exact decode_encode hv
      rw [hdec] at hh
      exact hh

theorem term_spec {σ : Type} (use : Consume σ) (n w : ℕ) (t pending : RawTerm) (out : σ)
    (hs : pending.length+t.length ≤ 3) (ha : ∀ a ∈ t, a.2 < n ∧ a.2 < 2 ^ w) :
    (termBits w t).foldl (bodyBit use n w) (.done .tag pending out) =
      startBody (use out (pending.reverse ++ t)) := by
  induction t generalizing pending with
  | nil => simp [termBits,bodyBit,startBody]
  | cons a t ih =>
    obtain ⟨p,v⟩ := a
    have H := ha (p,v) (by simp)
    have ht (a) (h : a ∈ t) := ha a (by simp [h])
    have hp : pending.length < 3 := by simp at hs; omega
    have hpt : ((p,v)::pending).length+t.length ≤ 3 := by simp at hs ⊢; omega
    have he : termBits w ((p,v)::t) = literalBits w (p,v) ++ termBits w t := by
      simp [termBits,List.append_assoc]
    rw [he,List.foldl_append,literal_spec _ _ _ _ _ _ _ H.2, pushAddress, if_pos ⟨H.1,hp⟩,
      ih _ hpt ht]
    simp

theorem terms_spec {σ : Type} (use : Consume σ) (n w : ℕ) (ts : List RawTerm) (out : σ)
    (h : ∀ t ∈ ts, t.length ≤ 3 ∧ ∀ a ∈ t, a.2 < n ∧ a.2 < 2 ^ w) :
    (ts.bind (termBits w)).foldl (bodyBit use n w) (startBody out) =
      startBody (ts.foldl use out) := by
  induction ts generalizing out with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨ht,ha⟩ := h t (by simp)
    rw [List.cons_bind,List.foldl_append, startBody,term_spec _ _ _ _ _ _ (by simpa using ht) ha]
    exact ih _ (fun t ht => h t (by simp [ht]))

inductive Scan (σ : Type)
  | width (unaryCount : ℕ) (out : σ)
  | cells (w remaining acc : ℕ) (out : σ)
  | rows (w n : ℕ) (state : Body σ)

def startScan {σ : Type} (out : σ) : Scan σ := .width 0 out

def scanBit {σ : Type} (use : Consume σ) : Scan σ → Bool → Scan σ
  | .width c out, true => .width (c+1) out
  | .width 0 out, false => .rows 0 0 (startBody out)
  | .width (w+1) out, false => .cells (w+1) w 0 out
  | .cells w 0 a out, b => .rows w (shiftBit a b) (startBody out)
  | .cells w (k+1) a out, b => .cells w k (shiftBit a b) out
  | .rows w n state, b => .rows w n (bodyBit use n w state b)

def finishScan {σ : Type} : Scan σ → Option (ℕ × ℕ × σ)
  | .rows w n s => (finishBody s).map (fun v => (w,n,v))
  | _ => none

private theorem scanCells_spec {σ : Type} (use : Consume σ) (w v : ℕ)
    (b : Bool) (bs : List Bool) (out : σ) :
    (b::bs).foldl (scanBit use) (.cells w bs.length v out) =
      .rows w ((b::bs).foldl shiftBit v) (startBody out) := by
  induction bs generalizing b v with
  | nil => rfl
  | cons a _ ih => exact ih (shiftBit v b) a

private theorem scanWidths_spec {σ : Type} (use : Consume σ) (w v : ℕ) (out : σ) :
    (List.replicate w true).foldl (scanBit use) (.width v out) = .width (v+w) out := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih =>
    rw [List.replicate_succ,List.foldl_cons]
    have H : scanBit use (Scan.width v out) true = .width (v+1) out := by
      cases v <;> rfl
    rw [H,ih]
    congr 1
    omega

theorem scanHeader_spec {σ : Type} (use : Consume σ) (n w : ℕ) (out : σ) (hn : n < 2^w) :
    (rowHeader n w).foldl (scanBit use) (startScan out) = .rows w n (startBody out) := by
  unfold rowHeader unary startScan
  rw [List.foldl_append,List.foldl_append,scanWidths_spec,Nat.zero_add]
  cases w with
  | zero =>
    have H : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w =>
    cases h : encode (w+1) n with
    | nil =>
      have he := encode_length (w+1) n
      simp [h] at he
    | cons b bs =>
      have hl : bs.length = w := by
        have he := encode_length (w+1) n
        simpa [h] using he
      have H := scanCells_spec use (w+1) 0 b bs out
      rw [hl] at H
      have hd : (b::bs).foldl shiftBit 0 = n := by
        rw [← h]
        exact decode_encode hn
      rw [hd] at H
      exact H

theorem scanStream_spec {σ : Type} (use : Consume σ) (n w : ℕ) (xs : List Record) (out : σ)
    (hn : n < 2^w) (h : ∀ t ∈ xs.bind rawRecord,
      t.length ≤ 3 ∧ ∀ a ∈ t, a.2 < n ∧ a.2 < 2 ^ w) :
    (streamBits n w xs).foldl (scanBit use) (startScan out) =
      .rows w n (startBody ((xs.bind rawRecord).foldl use out)) := by
  unfold streamBits
  rw [List.foldl_append,scanHeader_spec _ _ _ _ hn]
  have H : xs.bind (recordBits w) = (xs.bind rawRecord).bind (termBits w) :=
    (List.bind_assoc ..).symm
  rw [H]
  have f (l : List Bool) (s : Body σ) :
      l.foldl (scanBit use) (.rows w n s) = .rows w n (l.foldl (bodyBit use n w) s) := by
    induction l generalizing s with
    | nil => rfl
    | cons a _ ih => exact ih (bodyBit use n w s a)
  rw [f,terms_spec _ _ _ _ _ h]

end Grid.RowBridge
