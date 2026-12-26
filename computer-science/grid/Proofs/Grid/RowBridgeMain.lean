import Grid.RowBridgeWrite
import Grid.RowOccurrence

/-! Any replayable signed writer can feed the framed row writer. The
first pass computes the header's row count. The second pass emits
that header and one row at a time. Neither pass records the previous
output or the intermediate signed bit string. -/
namespace Grid.RowBridge
open Grid.ScanDigits Grid.Complexity.Stream

abbrev Source := (σ : Type) → Put σ → σ → Option σ

def asSource (bits : List Bool) : Source :=
  fun _ put out => some (bits.foldl put out)

def countRows (src : Source) : Option (ℕ × ℕ × ℕ) :=
  (src _ (scanBit (fun seen _ => seen+1)) (startScan 0)).bind finishScan

def writeBook {σ : Type} (src : Source) (put : Put σ) (out : σ) : Option σ := do
  let (_, n, terms) ← countRows src
  let B := printedBound n terms
  let out := putDirectory put B terms n out
  let result ← src _ (scanBit (putTermBook put n B)) (startScan out)
  let (_, n', out) ← finishScan result
  if n' = n then some out else none

def bookBits (src : Source) : Option (List Bool) :=
  (writeBook src (fun l b => b :: l) []).map List.reverse

abbrev Writes (src : Source) (n w : ℕ) (xs : List Record) :=
  ∀ (σ : Type) (put : Put σ) (out : σ), src σ put out = some ((streamBits n w xs).foldl put out)

theorem legal_terms (n w : ℕ) (xs : List Record) (hn : n < 2 ^ w)
    (href : Grid.RowTransfer.References n xs) :
    ∀ t ∈ xs.bind rawRecord, t.length ≤ 3 ∧ ∀ a ∈ t, a.2 < n ∧ a.2 < 2 ^ w := by
  intro t ht
  obtain ⟨r,hr,htr⟩ := List.mem_bind.mp ht
  exact ⟨(rawRecord_shape r).2 t htr,
    fun a ha => ⟨href t (List.mem_bind.mpr ⟨r,hr,htr⟩) a ha,(href t ht a ha).trans hn⟩⟩

theorem countRows_spec (src : Source) {n w : ℕ} {xs : List Record} (hs : Writes src n w xs)
    (hn : n < 2 ^ w) (href : Grid.RowTransfer.References n xs) :
    countRows src = some (w,n,(rows n xs).length) := by
  rw [countRows,hs,scanStream_spec _ _ _ _ _ hn (legal_terms n w xs hn href),
    countTerms_spec,Nat.zero_add]
  simp [Option.some_bind,finishScan,finishBody,startBody,rows]

theorem writeBook_spec {σ : Type} (src : Source) {n w : ℕ} {xs : List Record}
    (hs : Writes src n w xs) (hn : n < 2 ^ w) (href : Grid.RowTransfer.References n xs)
    (put : Put σ) (out : σ) :
    let rs := rows n xs
    let B := printedBound n rs.length
    writeBook src put out = some ((Grid.BookTape.tape B n (points n) rs).foldl put out) := by
  unfold writeBook
  rw [countRows_spec src hs hn href]
  dsimp only [Bind.bind,Option.bind]
  rw [hs,scanStream_spec _ _ _ _ _ hn (legal_terms n w xs hn href)]
  dsimp only [finishScan,finishBody,Bind.bind,Option.bind,startBody,Option.map]
  rw [if_pos rfl,putTerms_spec,putDirectory_spec]
  simp only [Grid.BookTape.tape,List.foldl_append,rows]

private theorem reverse_fold {α : Type} (l a : List α) :
    (l.foldl (fun s b => b::s) a).reverse = a.reverse ++ l := by
  induction l generalizing a with
  | nil => simp
  | cons b t ih => simp [ih,List.reverse_cons,List.append_assoc]

theorem bookBits_spec (src : Source) {n w : ℕ} {xs : List Record} (hs : Writes src n w xs)
    (hn : n < 2 ^ w) (href : Grid.RowTransfer.References n xs) :
    let rs := rows n xs
    let B := printedBound n rs.length
    bookBits src = some (Grid.BookTape.tape B n (points n) rs) := by
  dsimp only [bookBits]
  rw [writeBook_spec src hs hn href]
  change some ((_ : List Bool).reverse) = _
  rw [reverse_fold,List.reverse_nil,List.nil_append]

theorem transcode (n w : ℕ) (xs : List Record) (hn : n < 2 ^ w)
    (href : Grid.RowTransfer.References n xs) :
    let rs := rows n xs
    let B := printedBound n rs.length
    bookBits (asSource (streamBits n w xs)) =
      some (Grid.BookTape.tape B n (points n) rs) :=
  bookBits_spec _ (fun _ _ _ => rfl) hn href

theorem decode_rows (n w : ℕ) (xs : List Record) (hn : n < 2 ^ w)
    (href : Grid.RowTransfer.References n xs) (hfits : ∀ r ∈ xs, fitsStack w r) :
    decodeStream (streamBits n w xs) = some (n, (rows n xs).map rowAsCube) := by
  rw [rowsAsCubes n xs href]
  exact decodeStream_spec n w xs hn hfits

end Grid.RowBridge
