import Grid.RegLocalFrame

/-! A record callback is the interface inside the producer. Fusing the signed
encoder with its consumer avoids buffering or decoding the intermediate
stream. The two replays still compute the row count and write the same bits. -/
namespace Grid.WriterRun
open Grid.Complexity.Stream Grid.RowBridge

abbrev Replay := (σ : Type) → (σ → Record → Option σ) → σ → Option σ

abbrev Replays (run : Replay) (rs : List Record) :=
  ∀ (σ : Type) (next : σ → Record → Option σ) (s : σ),
    run σ next s = rs.foldlM next s

/-- The bit receiver owns the output tape. A completed record has at most
three references per term and at most two terms. -/
def putRecord {σ : Type} (put : Put σ) (n B : ℕ) (s : σ) (r : Record) : σ :=
  (rawRecord r).foldl (putTermBook put n B) s

def countRecord (seen : ℕ) (r : Record) : ℕ := seen + (rawRecord r).length

def writeBook {σ : Type} (run : Replay) (n : ℕ) (put : Put σ) (out : σ) : Option σ := do
  let terms ← run ℕ (fun seen r => some (countRecord seen r)) 0
  let B := printedBound n terms
  let out := putDirectory put B terms n out
  run σ (fun s r => some (putRecord put n B s r)) out

private theorem fold_some {α β : Type} (l : List α) (f : β → α → β) (s : β) :
    l.foldlM (fun u a => some (f u a)) s = some (l.foldl f s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a _ ih => exact ih (f s a)

theorem fold_records {σ : Type} (use : σ → RawTerm → σ) (rs : List Record) (s : σ) :
    rs.foldl (fun u r => (rawRecord r).foldl use u) s = (rs.bind rawRecord).foldl use s := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => rw [List.foldl_cons, List.cons_bind, List.foldl_append, ih]

theorem count_spec (run : Replay) (rs : List Record) (hr : Replays run rs) (seen : ℕ) :
    run ℕ (fun s r => some (countRecord s r)) seen =
      some (seen + (rs.bind rawRecord).length) := by
  rw [hr, fold_some]
  change some (rs.foldl (fun u r => u + (rawRecord r).length) seen) = _
  have h (u : ℕ) (r : Record) : u + (rawRecord r).length =
      (rawRecord r).foldl (fun n _ => n+1) u := (countTerms_spec ..).symm
  rw [show (fun u r => u + (rawRecord r).length) =
    (fun u r => (rawRecord r).foldl (fun n _ => n+1) u) from funext (fun u => funext (h u)),
    fold_records, countTerms_spec]

theorem writeBook_spec {σ : Type} (run : Replay) (n : ℕ) (rs : List Record)
    (hr : Replays run rs) (put : Put σ) (out : σ) :
    let rows := RowBridge.rows n rs
    let B := printedBound n rows.length
    writeBook run n put out = some ((Grid.BookTape.tape B n (points n) rows).foldl put out) := by
  unfold writeBook
  rw [count_spec run rs hr]
  dsimp only [Bind.bind, Option.bind]
  rw [hr, fold_some]
  dsimp only [putRecord, zero_add]
  rw [fold_records, putTerms_spec, putDirectory_spec]
  simp only [Grid.BookTape.tape, List.foldl_append, RowBridge.rows, List.length_map, zero_add]

theorem realize {σ : Type} (run : Replay) (src : Source) (n w : ℕ) (rs : List Record)
    (hr : Replays run rs) (hs : Writes src n w rs) (hn : n < 2^w)
    (hrefs : Grid.RowTransfer.References n rs) (put : Put σ) (out : σ) :
    writeBook run n put out = RowBridge.writeBook src put out :=
  (writeBook_spec run n rs hr put out).trans (RowBridge.writeBook_spec src hs hn hrefs put out).symm

def bits (run : Replay) (n : ℕ) : Option (List Bool) :=
  (writeBook run n (fun acc b => b :: acc) []).map List.reverse

theorem realizeBits (run : Replay) (src : Source) (n w : ℕ) (rs : List Record)
    (hr : Replays run rs) (hs : Writes src n w rs) (hn : n < 2^w)
    (hrefs : Grid.RowTransfer.References n rs) :
    bits run n = RowBridge.bookBits src := by
  unfold bits RowBridge.bookBits
  rw [realize run src n w rs hr hs hn hrefs]

end Grid.WriterRun
